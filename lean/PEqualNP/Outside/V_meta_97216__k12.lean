import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97216__k12_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x1177ffff1177ffff1177ffff1177ffff1177ffff1177ffff1177ffff1177ffff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x333377777777ffff333377777777ffff333377777777ffff333377777777ffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x11571f5f11571f5f11571f5f11571f5f11571f5f11571f5f11571f5f11571f5f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x155715571f5f1f5f155715571f5f1f5f155715571f5f1f5f155715571f5f1f5f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1313575757575f5f1313575757575f5f1313575757575f5f1313575757575f5f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x113355771177ffff113355771177ffff113355771177ffff113355771177ffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33333fff33ff3fff33333fff33ff3fff33333fff33ff3fff33333fff33ff3fff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1113155711571f5f1113155711571f5f1113155711571f5f1113155711571f5f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x11131557115715571113155711571f5f11131557115715571113155711571f5f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(19, 3), (25, 9), (26, 10), (27, 11), (19, 17), (25, 17), (19, 18), (26, 18), (25, 24), (26, 24)]
def r1sG : List Nat := [19, 25, 26, 27, 19, 25, 19, 26, 25, 26]
def r2sG : List Nat := [3, 9, 10, 11, 17, 17, 18, 18, 24, 24]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x32e4859b
  | 4, 0 => 0x9d277db139a0613537c7aded2543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000f0ff0f0000c0c0c0c5050505f000f00c0c0000a0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xaa7453e4aa04aa34
  | 5, 0, 0 => 0xaa74
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5ec00ffedda13aeb757b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xec0ffc0cdf130e30030
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_27

namespace S_47
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (35, 3), (5, 4), (7, 6), (14, 6), (13, 9), (41, 9), (14, 10), (15, 11), (43, 11), (13, 12), (14, 12), (35, 33), (37, 33), (41, 33), (35, 34), (37, 36), (39, 38), (46, 38), (41, 40), (43, 42), (46, 42), (45, 44), (46, 44)]
def r1sG : List Nat := [5, 7, 35, 5, 7, 14, 13, 41, 14, 15, 43, 13, 14, 35, 37, 41, 35, 37, 39, 46, 41, 43, 46, 45, 46]
def r2sG : List Nat := [1, 3, 3, 4, 6, 6, 9, 9, 10, 11, 11, 12, 12, 33, 33, 33, 34, 36, 38, 38, 40, 42, 42, 44, 44]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4ee74ca3
  | 5, 0 => 0xd975ad84cec1e1d57bde9db26f36f0fe5f9ec3ff3b576e79058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f0aaaa0000aaaaffff00000000555500005555ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000a0a0
  | 0, 1 => 0xffff0f0f00000f0f333300003333aaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3216b55316a5532695321685732165532165532145
  | 6, 0, 0 => 0x532165
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffadfbb7fffc909481120fc4ff07396deeda6e6cb7eedf
  | 0, 1 => 0xdbd8c69211259192b7e484
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc1c0039b1fffc001ff1938f80fe063860e0da0e6c00e000
  | 0, 1 => 0xfff9c79f1f25f19200e000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (35, 3), (5, 4), (7, 6), (19, 17), (21, 17), (19, 18), (50, 18), (21, 20), (23, 22), (54, 22), (35, 33), (37, 33), (35, 34), (50, 34), (37, 36), (39, 38), (54, 38), (50, 48), (51, 49), (53, 49), (53, 52), (54, 52)]
def r1sG : List Nat := [5, 7, 19, 35, 5, 7, 19, 21, 19, 50, 21, 23, 54, 35, 37, 35, 50, 37, 39, 54, 50, 51, 53, 53, 54]
def r2sG : List Nat := [1, 3, 3, 3, 4, 6, 17, 17, 18, 18, 20, 22, 22, 33, 33, 34, 34, 36, 38, 38, 48, 49, 49, 52, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 7
  | 5 => 29
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb1b1ba559fb9208c920db2a45fdb423d41604e6113fca46b130c2408
  | 5, 0 => 0xfaeab9ccea68ececcb1e7674ba0a573eb2f7dd24a52812d9a46c1a028f028b4c842ec11f81b750a679d197a072d37f0d6e9c74856e0939926b66dd1d688ac3ec68111a2b63f25c0d5f214d135b331a8b58d845e656438df54a29e99d46dfac1d3ffe129035c853791cdd36261b036c2a046f0bf6
  | 6, 0 => 0xfc6186b5fab4a6aebf98b147ba2e0454a3f876e66e21827567d0cec244608fe22932dee32352f7d61249c6e811927a610ed4e76f0259a61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000fc00fc00f000f0cc00cc000000003300ff003300ffff00cc00000000f000f000f000f0cc000000cc0000aa00aa00aa00aa
  | 0, 1 => 0xff003300ff0033cc00cc00cc00ccff00cc00ff00cc55005500550055fc00f000fc00f0cc008800cc0000ff000000000000cc00cc00cc0000
  | 0, 2 => 0xff00ff00ff0000ee00ee00ee00ee88008800880088ff00ff0033003333003300330033ff00aa00000000ff00ff00aa0000ff000000ff0000
  | 0, 3 => 0xf500f500f500f500000000ff00ffee00ee000000000000ff000000ffcc008800cc008800000000cc00ccff00ff00aa00aaaa00aa00000000
  | 0, 4 => 0xaa000000aa0000ff00aa00ff00aaff000000cc000033003300ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8504c42c504041c2280424220041c6040408500440c20404
  | 5, 0, 0 => 0x1c20404d5008e01a51d00880147402313565008e61572423805002141010708e04c51d0096555008504051cb3810154402013549008e015140238051cf08e01473420405
  | 5, 0, 1 => 0x741f38c51d02ce014784238054023808147081015508e01c794741f38051c2013714238101e540274e014708e31c508e14101474026c05
  | 6, 0, 0 => 0x740238c51d008e00c61cd40238061d024238061d009638061d008e01565c740238061d008e14061d008e013600708e01c51d008e01c600740201351d008e023600708e04051e24023806
  | 7, 0, 0 => 0x74023805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9047fffaee7b6410c6e4bbfed90473972ce723688e6edff
  | 0, 1 => 0xfdafeacf6edbbfb7fdd191200ffaffbcf6ed33f224013dbb4c
  | 0, 2 => 0xffffe67fffffc4952ddfff699612248fffc823ffff99f91fc4
  | 0, 3 => 0xefaf5980037dfffe41006e03b9eddb7000259bfffffee6e008
  | 0, 4 => 0x7006e27fffffff23688c24df7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00063e70c01b0001ffe4fffec00063870c00036006060cf
  | 0, 1 => 0xf93fe88366cbbfb3fdd9f9f30c70f980006c03e000000d9b00
  | 0, 2 => 0xffffe01b7efbc00001dffe4d1f93268fc18003ffc181f01fc0
  | 0, 3 => 0xcfcf980007ffcdbc0000fe03f000d870006cbbffc19e606000
  | 0, 4 => 0x3000607c1ff3fe03601f27fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 13
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd8bd5f1b89b3a80d3042056d
  | 5, 0 => 0xf861e2b8e6a16543d76890fed1707197a5e2e6eba0dd3c668f1cbef18c479de67fe3eaac79ebcb45659c91b344dd4d5e16a391a0
  | 6, 0 => 0xede69525d1cd36f1a5e2e6eb9661eed3963660d17af1d1cd2659db28236d2b7b0893e0840322b61c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x31084200841008031084200
  | 5, 0 => 0xa100000184000084100000084000000000000284000006100000000000084100000084000000000001004000084100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (25, 9), (41, 9), (26, 10), (27, 11), (43, 11), (19, 17), (25, 17), (19, 18), (26, 18), (50, 18), (25, 24), (26, 24), (35, 33), (41, 33), (35, 34), (50, 34), (41, 40), (43, 42), (58, 42), (50, 48), (51, 49), (57, 49), (57, 56), (58, 56)]
def r1sG : List Nat := [19, 35, 25, 41, 26, 27, 43, 19, 25, 19, 26, 50, 25, 26, 35, 41, 35, 50, 41, 43, 58, 50, 51, 57, 57, 58]
def r2sG : List Nat := [3, 3, 9, 9, 10, 11, 11, 17, 17, 18, 18, 18, 24, 24, 33, 33, 34, 34, 40, 42, 42, 48, 49, 49, 56, 56]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 11
  | 5 => 102
  | 6 => 119
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7c05570a8e1e0c3974db99166c5e3b65e97d6763e51708636914995313d80922f9a20482373db4a0d6bafbd
  | 5, 0 => 0x57a28dd3573cfb2e55a5bc8754abd7a9531963d250a8cb804fbfa50d4f4e51d14ea4802c4e9fa99d4ca6f86a4c1250dc4ba1a2d74acf28f348eb3d95480b13b746c5bcb44681cc06462b7d4e44f886f04281d5cb426726bc40677a1a3f4a600f3d8a7e9e3cebe3cb3a0b656339ce784a36592b5735f56ada353afde231ebfe9b31a80ded2dec53182cf183872c298d462b49df182a971f5127882bf8255e59782551b6502348de19230ab1c31c2b91e015d2c02015c7fb381527bcfd13c649f30fb50d6c0f350b180dcc620c0d84f0fe0d52fb8808f8d7720886f90b06ada57b063d2b6d061686e205bb7c08053ff4f80401544503f3e90602b6be6900821998
  | 5, 1 => 0xf223f341e0ff092fd91be07fd6146af8ca1c9840c876af73c232fe10c1b308e7c16c6460b73768a7b1591820b0c9d09da8a0e90ca7d46140a19d14299fcf81cd9e96363499fdc88a9350153091715b768c01d3f88a975eb08373639f7daeae6a7b360c1d795292f674f507886f2cf4196eecf4856e5a87dc6bfedd6d6b62ecc6699167cb690212fa641c84cb63508bcf6135abd35b794efd
  | 6, 0 => 0x519c681a50fd74fb4faa48a44db527d74bc13e3c4bbcd9454a002b7b495a244b48d48d6a480b13b74677704444c40fa44446364142ab7d4b400634443f6479383de9876c3d5622633cfbeaba3c55fb053aeb8cb53aa69dd8385ec8e53794ccb334c5507734996d143483af6e3416765831a80ded3060454f2f4793972c72e12729dfe903249d61082476f5f622e0944b22dc14201f65d2121c69f4651c2d5a561c2b91e01c2883c71bc5544f1bad76361afd6b9b15ba0beb1589951915862d3b15502880134e83c4125ffa721227ae880fd568ce0f63a6900e5af45c0e310d2b0d6ebd47093102920911589f090c821007e169e406a72c5f0657c985029e0a34
  | 6, 1 => 0xf0dd32ccefa8af33ee82f3c0dc502ae6da90f8f0d50c53cbcf7e460eca1aedeabc640ccdbc5f363ebb341e12ac2d6267a967b509a3ff4a9ca017110392cc13e38f8041d08b8e7110883e11d28747e9818715e09a86ef544e84125e4a807c05e37f60166a7cdff2217bb00366795292f6766ca3b675b96b537493c4e0734caeea6d380ad06b26dd0e69e39a5d670c46a4641c84cb640fd9c661acb03861422f3f5f90f1ee5f5742815ebcee5f5e119dbf5d38c3005d0e41fb5d06a59a5cf4d2525bafac8c5b7c3a935af908cd54abd7a954a8fd2553f08e0653660379
  | 7, 0 => 0xebb17d13cf7e460ebc640ccdbc5f363ebb341e12a967b5099374a8b27407ca1a6ecbae435bafac8c3d562263104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a0000f000f000f000f00c0c0c0c0c0c0c0ca0a05050a0a0505f0f0f0f00000000f080f080f080f08e0e00000e0e0000a0a0a0a0a0a0a0a
  | 0, 1 => 0xa080a080a080a085050a0a05050a0af000a000f000a00f0f00000f0f0000e0e0a0a0e0e0a0a3030c0c03030c0cf0f0a0a00000000c0c08080c0c0808
  | 0, 2 => 0xa0a0f0f0a0a0f0f0000a0a00000a0a303030303030303f0c00000f0c0000505050505050505c0c03030c0c0303f0f00000f000000a0a0a0a0a0a0000
  | 0, 3 => 0xf0f0f0f00000505f0f0f0f0a0a0000505050505050000f0f01010f0f01010000f0f00000f0f00000000f0f0f0ff0f08080f0f0808c0c00000c0c0000
  | 0, 4 => 0xc0c0f0f0c0c0f0f0000c0c00000c0c808080808080808c0c0c080c0c0c08a0a0a0a0a0a0808e0e0e0e00000000f0c0f0c0f0c0f0cf0f0f0f0a0a0a0a
  | 0, 5 => 0xc0c0c0c0c0c0000f0c0f0c00000000a0a08080a0a08080000e0e00000e0e00f000f000f000f303030303030f0fe0e0e0e0e0e0e0e1010f0f01010f0f
  | 0, 6 => 0xf000f000f000000a0a0a0a0a0a0f0fc0c0c0c0c080c08f0f00030f0f0003c0c0f0f00000000505050505050f0ff0f0c0c0f0f0c0cf0f0a0a0f0f0a0a
  | 0, 7 => 0x30300000303007000700070007c0c0c0c0c0c0c0000f000a000f000aa0a0a0a0a080a08303030303030000e000e000e000e00f0f0f0f0f0f0000
  | 0, 8 => 0xf0f0f0f01010101000050500000505f0c0f0c0f080f08f080f000f080f00f0f05050f0f0505505000005050000c080c080c080c08f0f0f0f0f000f00
  | 0, 9 => 0x3030f0f03030f0f70707070707070700f000f000f0000f0f0f0f00030003f000f0c0f000f0cf0f0f0f03030000c0c0c0c0c0c080800000000f0f0a0a
  | 0, 10 => 0xf0f0f0f0f0f0f00a0a0a0a08080808f0f0f0f0c0c0c0cf0f0f0f0f0a0f0ac0c0c0c08080808000000003030303f0e0f0e0f0e0f0ef0f0f0c0f0f0f0c
  | 0, 11 => 0xf0f00000c0c0000f0f03030f0f0303f0a0f000f0a0f00f0a0f0a0f0a0f0a202020202020202f030f030f030f03f0f0f000f0f0f00f050f050f050f05
  | 0, 12 => 0xf0f0f0a0f0f0f0af0f0e0e0f0f0e0ef0c0f000f0c0f00f0f0f0f05050505f000f0f0f000f0f5050f0f05050f0ff0f0f0f03030303000000000000f0f
  | 0, 13 => 0xf000ff0f0f0f00000f0fa0a0a0a0a000a00d0d0d0d0d0d0d0d005000500050005808000008080000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x61890041234287422182904061808f4061828e406344074063010b4061800a4121840740618284406080804
  | 5, 0, 0 => 0x63032400a0c6060a8d460644149a830c14c105068430100a806060a41418602149a9f181828053c1829800a0c6060a75419c0c1402860a4cd9a5066431800a0c3052e59418c0400aa8328182935
  | 5, 0, 1 => 0x61801536a246060055418630016a83181948f5061828058a303294495418526acda83181802a506194814aa19105006d41860a01428318189955180828034a0c32700994f0c0c149a830c040255
  | 5, 0, 2 => 0x631b8520a0c6370055418c0c15b2831819a80506d030500a19985006d41940c147a8c5c18c0051800aab34a0c6061695418c0c1592836218c13560243050ea0c32f006d462e0c149a830c1481b5
  | 5, 0, 3 => 0x63068800a0c60500f9418c0cf4029e18182805063028078a0c6060aed460d0a00d283181803a50631c854aa0c6390a4d41861000da8c0ca529a5704430500a0c6375e01448c0c2002830c042805
  | 5, 0, 4 => 0x943030500a0c606920146060a0242836218c0058e3030500a303051e6941860a1e328318a52ab5063228500a0c6440a0141c30c1612831886080506c03050ea2460500ad600c0c1482830c6003f5
  | 5, 0, 5 => 0x123068500a0c6050135462e0c00aa890c1401b518149ab34a0d8060e55418c0c40aa86021401a53c3030520a503050069660c0c14028c0c88015506301294aa18015366941820a00da83961401b5
  | 5, 0, 6 => 0x1862654da83621804f56218c0034a0c606533941810a015a9e60182805
  | 6, 0, 0 => 0x630305a60181860a00a9b6070c6060a01818c0c160806063030501498003181828f506328860a01818c0c149c2606303290a01988c0c1401a606303004a55818c0c0099560630318005581d01818280606303050099818c42180156
  | 6, 0, 1 => 0x6303000e55818c0c14056606301060a01818c0c1404f63c30305001daa83181402b606308860a0186060a0129a6000c606265546060a0099a6a80c6060a0186215c1828061818298006986210c1401a671006060a019003181402b6
  | 6, 0, 2 => 0x6c06060a4d818c0c14015618182800e6981de181801560632e860a01818c28182806800c6060055818c437028060630305016d818cb418015607646060a4d819918182806000c3002a6d418cb0182806003030526696b8318182806
  | 6, 0, 3 => 0x630305018181b00c14007660246060a01818c0c1404260632e0600558606528828060764305006d81860a00d9660630305004180030c04280506194810a0180060a00d9a50632f860a01818c0c042806000ca060a0146060a00d9a6
  | 6, 0, 4 => 0x700c6065e01b20318182936078c305006d81b018182876063030b0a019c03181829060618297006d818c0c1402d6700c60600558003181801550630305018981b10c14c00600786060a01708318182806400c6060a4d81b00c1401b6
  | 6, 0, 5 => 0x631086300181b10c1401b606303054a4d818c0c14c136000d8863001418c42182936063030501a181e718182806aa0c305006d8606521401a607986060a0181b118182936000c280566d40036018287506332860a01818c0a0159b6
  | 6, 0, 6 => 0x6c06060055818c0c1402560630305004d818c0c14c006800c6060a4d81b118182806063030501ad818c0c1499b6063036a0a4d818c521402b6063030500fd818c0c140466063030501a5818c0c14b806063031800959c0360182806
  | 6, 0, 7 => 0xc0a0159a507786060a01818c0c1406d606182803699b603181828060770305006d800318182935
  | 7, 0, 0 => 0x800c6060a0180031818293506303050095818c0c1401360630305300181b118182806400c6060a0181d91818280600303050069400318180155063030500559c0318182806000c6060a01418c0ca42806
  | 8, 0, 0 => 0x318182805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7004e979cb57c9edbbcdc013a5fff212bddf7fffc8fed5cdd3ef
  | 0, 1 => 0x7374fbe3fec5ae72d5f3f23fb5ffffffd895146fff212a7b6ef3
  | 0, 2 => 0x7374fbc0dc04a6124433f23fb58c8b04276aeb9fc8f4d1cdd3ef
  | 0, 3 => 0xfff212bffdbef8c8b043f23fb503701280037b5fedffde722eb1
  | 0, 4 => 0x9ffbbec0940421250b8e7b6ef37374fbfffc84afffffffffdbef
  | 0, 5 => 0x9edbbcfffc84a7254f9c0dc04a18d2a0d84910cffffffc0dc04a
  | 0, 6 => 0xe72d5f1cdd3ef9edbbcff23fb59ff212a322c10fedffdfffffff
  | 0, 7 => 0x1200202208009edbbcc634a837374fbd84910ce72d5f3ffffff
  | 0, 8 => 0xfff2128000000fffffffdcb7fdfc8fed6322c109659bcffffd7e
  | 0, 9 => 0x637453bb6bd1c18d2a0fffc84ae77d5fbffd94e9edbbcc0037b5
  | 0, 10 => 0xffffffdcdc2ebfffbbefffffff9ed2b8c001104fffffffffffff
  | 0, 11 => 0xfc8bac7f6bfbdf72dff7ddf7ff61244339cb57cffafff7bebd7c
  | 0, 12 => 0xfffffffffffffffafff7ffec5ae77d5fa3fec5afff6538000000
  | 0, 13 => 0xa07ffc84a73745ba7b6ef308820004002a1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30006031c307c06c39ccdf0190fff00031c307f3003e00c0c1ef
  | 0, 1 => 0x1bf20fe6fc00c1b3e03f803033fbffb31f3f830000000e63
  | 0, 2 => 0x37f07fc00c06ff93c633003e00cfcf84004ce0cf80c000c0c180
  | 0, 3 => 0xfff0043ffc180cfcf803e43f8007f01fc003ffff80ff8c000e00
  | 0, 4 => 0x7f39fc1b0073000018c180e73303078cdbc000c7cf9ffffc1ef
  | 0, 5 => 0x6c38031f0000300078c1bc07f38f3e0fe4f1ff36f3fff3ff07f
  | 0, 6 => 0xc70c000c0c1ff06c01cfe0ff8007f00033f3e7ffecffcfe0ffef
  | 0, 7 => 0x130030e3cf8006c39c0e0cf8330301bfe4f18006001f3ffff80
  | 0, 8 => 0xfffc0001f0010c7cc1ff1c307cffcfe43203e0006001cffff07c
  | 0, 9 => 0xfffc7ffffff9c38f3e03ffc180c7cc1fffff18006c398c003fef
  | 0, 10 => 0xffffff0c0c063fff39cffff1ff06c018c00318cf7fffffff3fff
  | 0, 11 => 0xf803803e4ff8cf70c7f3dcf1ff3030633fcf1fcff0fff33f3e7c
  | 0, 12 => 0xff3fffffbffffc70f9f3fffe10c7fc1ff3ffe7ffffc63000007f
  | 0, 13 => 0x3e0fffc07f30301b33f3e7308c3800000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 110 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 110 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 110 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 110 then wireAt i else 0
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
  | 4 => 5
  | 5 => 54
  | 6 => 74
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc0cfa1cca8fa8e8b902d141844cf98053e4d1887
  | 5, 0 => 0xe300b188e272627fd15eb9eccf7e460ec7790d20c4034cd6bfc65702bf22f0bbbadb6f9fa6f5d577967b719a91752b198e23c4498bdf46858bc1a55771fd0d556ecbae436c6ec55b68a4bde0670c46a46312923e60c3122b5d4e77d15d15bada5bafac8c536bac1a5034b3544d507cb844c40fa440599b89400634443e10334d3858689d36ba2bea338667e62f91c9742f4793972a3a5d1529de22a228a5e3131fc687291e03d84a1984a791192361bb15e317cc0f63a6900f0260ba0ec24c770c16d21b0970e87a0906c89c0658de2f02f57739020147a0
  | 6, 0 => 0x92e607d58feb42498eebea598e23c4498d6399e48902944a812576f38114018c78f12a1a74bf188e7407ca1a71f4eae16ecbae436cb2dc48638b81de5fa23d215f4ab62b58f63c6558f1d00353de0391523241d6501b71054ee98b7b4d507cb84d0b67864c2c264e4b7aca9c49ce25c8494e4b354638bc0343cbfcf342ab3da93f6af7753ce606333983e33f396d0f6e38c9eb16380242eb36af15f8305ed37a2d2ec19c2cc19fda2b11d46e28a459e924bd8a7824076732213b33881c311d641a7060ed19c45e5414ecd21f104786801036f8d60fb6f6d10f0260ba0e6d31dd0bbb60490a625f7c06b4a1570620e99a044cb8d60447e2470387678202ba013b
  | 6, 1 => 0xf6194ea3ebb17d13d9ec5d2dd6dc53aebd59f062b8ac1506a828d88ca3f04d9fa2c942209374a8b2
  | 7, 0 => 0x78f12a1a6cb2dc48638b81de4638bc0343cbfcf3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2104c200c0130805004c200c03108071084200
  | 5, 0 => 0x130404000000100018400000000000018400000000100038404000c10100210400000a10000038400004c10000008400000000000008404000a10100028400000000000038404000000100100400000000000000004004010000000000000e10100100400000610000100400000e100000084000048100
  | 5, 1 => 0x400c010100100400000210100038404000210000310404000000100028404000a10000018404004010000000000000000100000000000000000000004000000100008404000a100002104000002100
  | 6, 0 => 0x38404000210100000004000000000000004000000100008400000000000000004004810000000004000210100000004000e10100000004000a10000000004000000100000004000000000000000000000100028404000000000008404000000100100400000210000000000000a100
  | 6, 1 => 0x18404000000100000004000000000000004000000100000000000e10000000004000000100000000000000000000004000000000000004000e10100038400000000000000000000210100000000000a10000038404000000100028400000000100000004000000100000000000000100000000000a100
  | 6, 2 => 0x38400000e10000000004000000100000004000e101000000040000001
  | 7, 0 => 0x1000000000000001000000040000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 102 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 102 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 119 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 119 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 6), (14, 10), (26, 10), (14, 12), (26, 18), (50, 18), (30, 22), (54, 22), (26, 24), (30, 28), (50, 34), (46, 38), (54, 38), (46, 42), (58, 42), (46, 44), (50, 48), (54, 52), (58, 56), (62, 60)]
def r1sG : List Nat := [14, 14, 26, 14, 26, 50, 30, 54, 26, 30, 50, 46, 54, 46, 58, 46, 50, 54, 58, 62]
def r2sG : List Nat := [6, 10, 10, 12, 18, 18, 22, 22, 24, 28, 34, 38, 38, 42, 42, 44, 48, 52, 56, 60]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [68437049476614]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffca0f57f4ceb5fabacbfffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f03f0ce30ea9ac907cf7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (35, 3), (5, 4), (7, 6), (14, 6), (13, 9), (25, 9), (41, 9), (14, 10), (26, 10), (15, 11), (27, 11), (43, 11), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (19, 18), (26, 18), (50, 18), (21, 20), (23, 22), (30, 22), (54, 22), (25, 24), (26, 24), (29, 28), (30, 28), (35, 33), (37, 33), (41, 33), (35, 34), (50, 34), (37, 36), (39, 38), (46, 38), (54, 38), (41, 40), (43, 42), (46, 42), (58, 42), (45, 44), (46, 44), (50, 48), (51, 49), (53, 49), (57, 49), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [5, 7, 19, 35, 5, 7, 14, 13, 25, 41, 14, 26, 15, 27, 43, 13, 14, 19, 21, 25, 19, 26, 50, 21, 23, 30, 54, 25, 26, 29, 30, 35, 37, 41, 35, 50, 37, 39, 46, 54, 41, 43, 46, 58, 45, 46, 50, 51, 53, 57, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [1, 3, 3, 3, 4, 6, 6, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 17, 17, 17, 18, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 33, 33, 33, 34, 34, 36, 38, 38, 38, 40, 42, 42, 42, 44, 44, 48, 49, 49, 49, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 59
  | 6 => 818
  | 7 => 1615
  | 8 => 429
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfadf2db3f6874ecaee83ca36e776916be2740047e1e2ea60e067d8c0dcfafcf7d6cf9e7fd0c8e70acc70c123c76c7d6bc5ffe3f2c599d776bf4555d3be02c5f6bc4ce644b7bad9f3b7ab0b2fb6eed59cb434601db3ea1e8cb11f9b36a7e2ec0ba0e56cf89fb10f679f6eafe099a73606964400dc93c40a2a91a3b1728fad54fd8aeb9f8689e2f8a9846648987eb3e915771ad84874d0c006711709a46eb321426c7e55b36bcedebf6ade0f2b69bbd79369a0563464032628619cd1a060fcfdaa5cd47fc25926e77140ba5b353d4f6ad73bc8d1f838b6d6a128d7f3c02643064223c528b21bc771ce0e216479
  | 6, 0 => 0x12a93527123931b2121d415511f0d17b118ac70011692337115fa3911123dc55110c790110d8f79d103446540fb71aff0fa30fe90f8e2b7c0f8aac2a0f3aec1d0efd143c0e9fc0db0e2146200e0365c40da2053a0d213aee0c2133e40bc2be070bb7f2590aafe8600a93c9550a7a72560a34a7db08c0717608b6f5e5089cf63d08886e4c085de8d207bf110f078aa6e806fed6a4060d28c706071a8105fef4af05e376d104ebb28c04a48fc5044c50f7043774010429e3cf041b54f604000b3703fe10b50362d43b0349bb5e02d69f1a02b093100264e3990249f1c102402263023c20fc01df7fda014ae29b012acba000ea71aa00ca939f00c1c63b00598859
  | 6, 1 => 0x2a9e2bc62a39884f2a192bc329c6a07a29aabd4a29a503c4299109a4294b3d33277c87dd26c8eb4726871db625f6d21c253e0ff124c2625e249b79c9243a193922a29df722867eec22649c5e22540d3d2204d48e21df3d1d212acd6b20d921aa2014f6ab1fd528dc1f0230531edeee741e71727d1e5d01b71e1608841e08e4c21df6b0161dc1a4da1daadea11d906ddf1d2538f01d11b6e41c660f9a1c4eba051ba1ee721b8978921adc55c31ad56e621abc21a51a8cf6ee1a1cd76319fda99d19d7a2dc196ca7cb17e9672d17ba9f9316ab8c8d16597d23165701d01615b49115268f3614d9595914a4243c146e894813c28c7213ad68fa1344276f12e2b22b
  | 6, 2 => 0x4064dfc440410a5a3f25fd303e5f9c3b3d0c85373d08f82f3cd6190a3ca514453bd2c6a83ba67adf3b7296e23b6c5d693b3d39543af2d4123a31095f3a0cb17239d7878039b9eed639a777663956271939452d34393a4abb38d4220938cda9053860a14c383ef5c937c8003637c57e49377e5c103756fa1036214d00359617743462eab933e541cf33671c96334396ad32fdf8c732951f29321a36d13218192a3209c3cc32008a2931c5695e31bf7a5931a95770313138da30e5f21a3063a092303949332fe2e0532fb703142fb352442f7ad77c2f28a87a2e7048a52dfa56b02dd1ad8b2cec6c9f2bc7bccc2b86667e2b83a60f2b533c942ab8b2b52ab3b970
  | 6, 3 => 0x518a1b8950e4481950bd46524f6b3f0c4f2ff3c24ee4194c4ecd92f74e838fd64e3cf9254dc83d8e4d97b7d34d7af3f24d1ff2134cc706e34cb8dc994ca413f14c9dcdca4c81aebf4c73adc54b856fb84b63d9cf4b5d1c364b294c914b0b819b4accd0644a9f721249f8dcd24947355048e6319848213b17481b4fe5479893a0475e5702474fc30547472e194740445a46d70a1a46b0c40f4688cade467eecf845b84e3845aa23ee456d4dbb4562475545187c3644c3682143e4d1b543aebfc643a6031e4384c8514371049c432bb46242d6b3d042b5338a42ad9c6542a66ad142792c7f4274edd6424b1022421e5f3741a68fca417ecd76412449ab4103f7c2
  | 6, 4 => 0x655760de65444c46653c621564f952e764ba1bf664201dfd64182a7d640a84c863c52cec63834aa4635e23ba6307a40662facecc62e093cb6286edd2625a4253623db8ec61db8c1561d813c061c2442461a85c2561a210066192d70c5f932b0a5f3c4d2a5f3c4a0f5dec9f995dea9a3c5de7f38a5dac2a085dab634b5d900afd5d38dd815c86ba0f5c5ce2b65c08387e5c0700345bf0e2135baa3e935ac31af95a85c654592c192358ad108258a6cb5258a3698a581e0aa657c0fe855738c89656e3265956a4981256452278562c596855cb2096550c1bfe54fb75e55483357b54761e8b5446ba0353ed5d7f532e86e05216040d51c8cde051b796f6519fe40d
  | 6, 5 => 0x79b3a730797e23cd78e0ed3a78d92649782415f177a096e0773ad1e177365ae1772dd00776360b0a760cee1f760b20f27566191c755eb33d74fe4a5f74d433ae74b898657482718873ee979673bf5a6973bf063b72ef6dca72e87a68726174b2723f03db723976ec7161940070fa58cb70e6aba870bde77a7076f8057048b57b7020915d700d937e6fdec58d6f049fa16efe35746ee453ac6eb306d46eaf552a6e474c536e37d0896df384186dd9e4066dce3ec56daed7776c21fa676be933226b2ed6a86a8fc1976a0153b269ddf4ba6995a67d69828d8368ea44c0689315516817e30867d59b0166dfd5d566bf861a667b89e2661467a165bc40d065964ad8
  | 6, 6 => 0x8ee588738e2e38be8d8bf1178d5ce3f68d42e7fa8d1551f88d0e12bb8c8121748c755d0a8c49bbdb8c0610d58b937bba8b5093dc8b320d008abd3d158a61d1288a18015f89ec9dcd89d05b238989ed48892c1d2388f6bf9588b592c98888c9e7888087398879260988263da48822b28487d2bcd08759faf887460dd787191cef86fdb9b2853ba659851dd989844d273d843966ac83dbe6fa8180451b817f4afb81252b0880b3e57b808545538003b4907fcd935b7fba106a7f67da827f5676647f31549b7f2cd48f7e5f1b2a7e29268b7d4a16757cd301e67cc86c177cc0f2277c9df7527c06f5ba7b40b9687af264757ae0a11d7ab6d2f37aa0140979eddc2f
  | 6, 7 => 0xa0c02c2ea0bf761da071c731a05e96c0a05da2c8a01207849f73f7109f43a1ca9f21758b9f0b7cc39efdaaf79ed2a53b9ebc5f909d5f2b019d13f6189cfc2e2a9cdd57e49cb770629c0552589b8547f69b83d2f69b6c2d699b67b3eb9b0732a39af18e7a9adcb3129a9df1299a6688a699bd0b2a998f8fd099256a869923329698f8faac98d3092098c09a86989e508f98789285986b00499845e13397e7c1fa97c569379700bb91968d735c965f7d1996557ece9619eba596053d6d9602e23c95521fb294240aa393637b899357cffb93193ded931566e392ccee7b929320c4923316c892247bbe90e36d768fd4d9798f4b88a18f4176b68f2f69968f013e46
  | 6, 8 => 0xb434601db430bedeb39d4d71b366e795b2f48c96b2e8dd48b2b1c5a5b2ac7dddb29ee532b27ae566b199ecffb17daeeeb11855a0b0cec9abaff00559af84d962af43e0bbaef48801aeab3a64ae6524b7ae2bd887adb0c883ad78166facf5d050acc03c9bac9ab39cac637b96ac463922ac200a56ac1ef04faba30cfaab99d814ab5de6dfab42051eab05a790aaf860f8aabd402daa8f6108aa84c811aa45d825a99a58eda9550891a8cb6c5ca7dc47e0a7b6b997a79c9d6da7454648a716c0d0a6e3d100a60a5984a6069ca6a5e717a5a5ac4aaca552e721a5363430a4e0dc78a449e919a3f27c38a3dd0a18a3a3c2c4a384d99ea1f7c6eba1c44ad6a126b72a
  | 6, 9 => 0xc9c0c485c8a4bdc9c7f6f96fc7dbf01bc76d08f5c672cac1c66735e2c5a453ecc52ddd54c48d3aabc47d4687c3c9f9ffc3addaf4c37339adc305db83c2e95dc0c2b1b8dec255a32fc2289928c1a81dd7c11888b3c0cd3770c0b12752c0920075c05fca4bc04cb9f2c049df83bf80a1adbf641216bf625b31bf3de6f0bf124768be868541be3d3a3bbd6bb6a7bcdcf3b6bcbe25e2bcb80fd9bcb5ee88bc68db6bbc4c1ab8bc238b31bb7dd12ebb6a6c29bb4a13b5ba6a27ffb99d485ab98347cab924f23cb8c66859b88005dbb877bcf7b853a286b84947d8b68300adb60bb918b60746b8b5b72fb0b54246d2b50e03cfb4f221bdb4ba3ca0b49e51aeb4351023
  | 6, 10 => 0xe182af3ce0418885df32a9a1def95d4adec927b6dea53823ddacc143dd8220e8dd542ad8dd4d4ba9dd252bbedd1a5b1cdcbd03bbdcab40e7da010b0ad9f9fb5ad8ee265ed8bfc027d88a24d6d81b5769d7f56e8fd7e6c4fcd7d47c79d7a442e3d6381cf3d5cd3068d59e56b2d4a15c9cd434feaed41e9489d40a1c2cd3cf3014d3c105cad3305c58d3225edfd206caf2d1c5a1a2d18e0737d18dc49fd167d17dd12fc961d12f78e9d0c1b6a5d0bc9dfad061f1fed0592dbdcf6ae6fbcf54d149ce57ec36ce1dc8c9cdfd02b4cdc9abd4cda7723ecd20e4fccd0a2ee1cca25ad8cc1b0ff5cbd0f0e2cb9bf356cb6ba677cb1fda0bcaecfae6ca81f258ca3dedf4
  | 6, 11 => 0xf17e3a7cf1750596f1601fd8f0d84392f0cd39d9f0b9267cf09dcfaef0986dafeff26df1efbe2d73efb15abdefa3d3ceef96949cef2de1d9ef1b8df0eea2a6e2ee894bbfee839dc7ee828bceee72c248ee568a0cee46e2d8edff7a58edf013deede7ff06ed44c8b2ecc50304ecb73138ec448b46ec017c18ebe74499ebc24527eb6741f1eb1a9bc8eb18fed1eafe0066eaeb6526ea43bbc7e9a8bf8ee989b504e9626b84e8af74c8e8aa3937e8951b23e8442042e80a176fe7fc7670e7f60c43e6f065a2e6a8bcb7e659e571e5a8788de489a61be44106b2e3879866e2d5c112e2c7c65be283b555e263b4ace22d262ae1fd7feee1ce3c1de1cb442ae1a0f5b8
  | 6, 12 => 0xfff0e45eff7b3cefff684333ff0d80a2fea4e05efe46e954fe42fb12fe2195f3fe19a631fda395f5fda13e9dfca6220bfc9ed9f0fc763637fc26dd9bfc02cecffa1d01d7f97145d3f94acfaef8fb8b5ff8ee09e8f8ce20e3f7a36eddf756f1f9f7492a17f6845a05f65e2a99f64991f0f62b4b74f60fd2ddf5ec7cddf5e29066f5372162f51824f0f4fecc89f4fbad49f424cd48f3389b02f30e492cf30184faf2bc0c90f2ae2c5cf2ab5983f28d05daf275fa9cf273b024f236ffd9f221ca1bf202dea2f1ecd2b4
  | 7, 0 => 0xa668a080a5db90d0a51d1c70a5133e10a2632930a200d4a0a07784409fb9995097f4255097a53e008eb11d108c0717608c04d1d083381a50814753608028ac80801277907e5086e07cb813407c8d1c207b89345078c5152074a9e19072330e406e0a38906d1977a06a471e50620bd3c06094b0a05c6c8a2050cdc2204fa6d9d04e70ca904dab32c04d4175504b1bc0e046f3483041767240408974203fe10b503b1e82a03afd081037feef9036a90620331cac6031029e102db817802975820027b432e0265ec62023de7c80229321f0224028a01dfe0b301dd076b01c7bd4b01b60d1501ace790018f91e4016dcd9800d64fc300bcc889008025c000252651
  | 7, 1 => 0x16b5a5a315613a261548cb7614b7c4bd14a31b9114a0bc12148f3e3a145be6f11425a52613e889c513ab2e5f138bc72e132f6d1512e4a74a12d6319e1255565b1229b727122391de1185825a1182c6e9117ddf4011514c77113c00b6112ec5f51100bba2108dfb001082e40b106d6529104dd56b0fcf05c80fb89c5c0fb19ba80f8f22d10f7f57400f713d840f5e8c8c0f4d50c40f44efe30f232de10ef2837c0eabbbcd0e2bde830e1170b10de050250dcca99c0db9ad4e0da2053a0d52fdb80d4b6ee40d2f75e70d17b2ad0d16ec7b0d152e4a0cfdf2310c20d2270c1f09b30c1de1fe0c1b94cd0bd00f4f0bb355150b9ee2060b9e8c080ae4e73e0a6f545e
  | 7, 2 => 0x212acd6b2118d8ca20e5768320cb0c8a20b14afe20a9da7420814bc42014b8841ff483da1ff253b41f90ec081f904b671ecad99b1ec106fc1eb906901e99e7201e9742441e82e74f1de93ccb1de210981dd645d51db9edd31d9ebe2f1d7fe65b1d64beba1d201f441d1a31a91d134ea11cbc6c011cb356241c5e2e211c3932451bd07d241b8f4bc21b60776d1b01564c1ae777391ac426e21a76b50e1a0a201f19f1274919d6702619bfab7f197a92de197293191954cdfe19524f05193d834c19324a8918b4aa2b18917f94185ae16017e17fa417e0543f17bc20f017919cb61782dbd417803e9d173fcca617340f3917015c72170095b516e53d6716c75507
  | 7, 3 => 0x2dd5e4112cfd4cb22ca054372c60eef42c42fb072c002f4b2bc1b1ad2b93415e2b77caf02b343acd2afbe5a92ae3339f2aca669f2abf74ef2a9e670e2a71985b29ebfa5729814ba0297400f8293e105d292cb8d428f432d3289b7f93287632fc28708577286f8452285367de283bdc1f282ec36b27d6774d27c003a927872db92773e4862730f4cd272db5f026e2372a26b85e48269d048525f87f7325c92d8825c7bf3b25c5372925836aef256a2da72565128125613c1524bff095246f838b23e4b78223e1233a23b0b5072399309c2328989d2304dae0228925932284b333226f301822253f4c218b094a216f8e3821677a512161cccc214d3e85213b8299
  | 7, 4 => 0x3545db6c3532e67c3526544434d3ac5d348e20d434779434346c53a43464738834417343340e40b1340c055d3403b3df33f5467333e9102333d8322e33b3dc6c338b14573357f35b33536a97334a2b7933102a5c32f5b1f632e0ac8132b01489328aacd0327951d13278a3aa3276ea7c32008a2931f3ad76315de65d3107d3ae30fab30230f1220030ec4ec230b5147d3098c381308f3f3f308ead5a308b8d4b308a8d7e303247ff302a880b301c9a4430108d352ff39f242ff00c9c2fe2e0532fcef3112f52df4e2f3d7c162f2664432f23f8c02eee210f2ee6a1a12ee471112ea605a32e8cc1e52e80ed852e19d2062e19b6e22e11824d2e0d38922dfd8d01
  | 7, 5 => 0x3eadf8b13e4fe5173e3948983e354ada3e209aba3dc651123da80a963d927cff3d68e4823d35d18c3d1bc8603cfa499c3cd565433c4e2a8a3c43a1fe3c0964e83bd23dc43bd1ee373b7296e23b27d3a13ad5b8b23aa36a393aa0f6463a9e17353a8916763a87e35f3a7c283e3a7a6f103a5372933a48df3c3a046aa139f7320a39e2597d397c9292395f96ae38f9f1d038879a073865c14c384577a03839e43038168c59380acf45380892c337e92b1b37b130ac37944ef9377ae475374bf4fe37460a90374100aa372231663709d18b36fc90e836f8386a36f1a5a336936f68367fe06b365b88e6364f253835d968a535c3171d3592eb57355a85df354c0f9d
  | 7, 6 => 0x49c137dd49b6faac49a0cb71499b52454988577f49693c0a495faea74947355048eaf00048e93b5348ae4b264887d501488041ea486b9cc54860daab485e935b4830af334819470e4804f0f947ae2d7e47989971470b4f5746da305e46da15bd46c5dd0646b17d4546a5aa934697f60b469151e1466a84624625c7c7461df00c45b5059c45b2ffb84587ac7f45256a4c444e189143f8662a43e12dec43db200343bdd24743bcd987439e6af1436627984362abf2435368dd42e485104258c7cf424c63d0423d3c4e41df900c41b769044197cdb14173da3e40d524be40677ecd400633023fe0c39e3fcfecc43fbcee743f96f1e83efbbcfe3ee60e733eb19472
  | 7, 7 => 0x544656545438ec1953e05ed2539fb7ea534612f9530dd6955302965c52fe543752f219fd52bc8da352996d67526c9b7d51ccfdab51451f3550fc017750ebe3bd50b00b3f50af841c508168075073a0255067d0f3504b97f05047705c503e3f225008758d5000697a4ffb3acc4fc4d3114f968dac4f84e4414f5a6fd74f3f67de4f09552f4f06e9054ef1dd984eabf50f4e5a8cf94e40162e4defa2b84dae62e54d6d7cb44d20604a4d121f5c4cd1a6274cc3be474cba213e4cad02654caa099a4c3bfec74bef9b8c4b9c124d4b6d7f204b59e9114b4480574b2460544aee95694acd49174acc8af24ac781234a4d8f334a4cd7ba4a0a94454a058ddf49c16cfa
  | 7, 8 => 0x5fbe902e5faaa4325fa2262d5f63a4c65f3c4a0f5f1837695f029dc15ef22cfa5e88f3ec5e656a0e5e2d20ca5e2b0c335e2767d55e1f89135d1815015d10e5535d0c7e285d03b9ec5cb2738c5c90af7e5c8e9f345c8c99095c46243c5bdb091e5bb9c0fe5b212d615affc35a5abecab35a9cf1fb5a96d7c95a79a54a5a656b815a5f46385a4238f359d88ff459d2e09259cb464e5997d10e597165865970d775594b89205943b165592a4abf58d7109c58c7185158bd7e3858304ff0580aba2257d412c6578b36a3578258d0574a3c075710d06856fc166256c28bb9565e118d56572be555dcb79c5593c9de55825803557784d65539a68b5522f610545cd279
  | 7, 9 => 0x699d81266986c1e169548d2469506ea2690950a268bee2ec68badc8d68832f49686279fb6845e96467d1992867c32a59677670876742a7d3672c09646722c01367068df566f41fba66e4cb6d667b89e2664bccff6625159d662141df65f7ea3565dc67c365dc2b3565af630c658fd57365819eda6575a4166555e603651a057864ef0a7e64ec986864ce7728649fdc3464943412643c9fe56412729763d45e74636314566354dce7634d4b7d633cbe4b62e9c1c962ce0a68629b960b6287a9766245d47962415fa362266e7c61db2acb61b1a3f561a7f2f161a59074616dfee361597ca7610981d060a9d917608a602b601d50b9601407685ff7d54a5fdd1504
  | 7, 10 => 0x71c45d7b71c312f171afb55271a8d4f071686d2e7162bd4571541dde7152b6dd71045df270d5313b70cd5ae470be612170ac39d1704b180270065eca6fc727d96fc2e2136f9d96116f9d17036f987e2f6f696a4a6f508a4a6f2eb18f6edf7c9c6eaf552a6e6a04f06e6656486e3433cd6e2ca2d66e09f0ed6df384186dc766ec6dc5812b6dbf36646dbdca856d939a626d7b8cdc6d25116d6d2479296cfba4ef6cee2f236ce2ddcd6c9372ab6c4406466c24c4ee6be1a7606ba8875c6b77d9276b5844706b408f3a6b2864856afb3f026af75d956accd4e26ac1261e6ac103f16ac0678d6aa680f36aa02f9d6a4b76f66a41b0736a2102706a20e39e69c67d53
  | 7, 11 => 0x7d6f894a7d6e9ad67d42df457d15cdf37d15484b7d0f3df37cc86c177ca027e27c9266867c7e1f537c3f68397b5f89e47b38ee6a7b2108ee7b07922d7ae56f737ac9b1e87aba2e2f7aade3e47aa4be5f7a9eb29b7a5120837a2c29837a0e315979f15f8f79d5350479c81d30797b37ee79716f92789e7b0c786dfc59786a66567862d68977d9cbd577c666a7773d6e7876e30130769ada32768fb0a37669dadc765f42f5761777c4760b20f2760085487527fdbd74cc57067440dbf17412504373e5a4f873c4e75773b11193739c80e8739605b47394312f7334bc72732b86d672fae8f172d87a3472c6c33e726be43a724243a37224683271faf0d171e21fda
  | 7, 12 => 0x85fefde18574e55285721f6a852511f5852202208515b8cd85079a6384eb872d84cdc56e84c8f40284b1beab84aaecad84831b26844f163184439cc984310318841531ea83bb53a483b377ea83ae4b3c83ac3e0b8392ebcb838cae8a8308306483079e2782c9e5be82b7dc9882b6236a829a5eec828f2ba3828b485b8277192482404fc18236f38f8232e66481a29664819b4b0881957b35816d22cc8167be348147aab081227ad18119fa028100a06180e3c6c6808420a28077f7198032d812803070bd80245b57802347c37f7cb5047f348d087f18940b7eeda02d7ed849657e9f37be7e6e11447e4c27237e151cff7de629e77da992dd7d908acf7d80ec7b
  | 7, 13 => 0x8e5910f58e4b49138e3270a98e29d7d78db72a9c8da5d4788d9af2608d81b37d8d7869e68d0a84aa8ce6acb38cb5433f8cac4f718ca1c75b8c839dfd8c39f18b8c120b358c096b588bfbdd9a8bf682a68be58ad68bdc7e198bbf8e4a8ba1dbf28b90331e8b3b80918b34a47b8b226ac38aa94f158a88182a8a7a9db88a710db58a1656d28a0f033c89f3be1789c7447a89c21aea89bbbd2689af8da28998ffc9898c341e8945ac3a89148cd388ed27e288c3bb4f88a97277888b0dc68868df0a8856635b8833f5518820d24187f2185f87d4a50f8778745f87693cd5874a584a8737715887276c6e869ca762868c39b5865f7def864345b386355d7386085821
  | 7, 14 => 0x99fe87bf995d02aa991a12f19897bb25986e80b79863be11984429e79839f57d9836ef26981060a69791bdef977cddc1977abe1e974a5a3996fce5c696d72ef996ac7d519677bd2a965c9589964ecda79635ae2395d6492b95cdd5a6955a7cc094f6110d94e8795694901383948722919486a72a9400e2b0938d5b47935cf7b5935b415d934f2dc4934eabff9340ec7092ce46f59281b4d39274f2959244de83923d794b9238ce439219467091f2313691d7069f91d39d78911fadd9910a122a90f1fd3290830544906c05738ff0a8ab8f4ddcde8f46728f8f2f8aec8f295bc48f0950aa8f037d7a8ef1cae28ee663538ed3aa658ec5f6a58ead3fb68e630283
  | 7, 15 => 0xa2dee76ea2785d63a26fa34ca26b8c33a25c45d6a22151bea20f8e61a204a732a1f4fb64a1ea4d8da1bcf586a1b636a0a1b60c82a17ec228a14b3eada10922f3a0eca533a09d03cba08d8ed2a072054ba06bbb55a06a0ba9a05b89aba03a73baa028cb9c9ff515579f75beff9f219ef39efdaaf79edb144d9ed42a8b9ed140a09e99c5e79e91afe89e7b41be9e5912e49e2dbe589df4f9a79dcf7e389d14bd429cf995a19ce503cd9cdc8e519c926e6c9c8ac0209c14133a9c13384c9bea9eb89bd8f2ff9bab3d6d9b52b2589b2dce579b2c44b59b0590289ad9e68b9ab180269a9d4eb79a5e5fd59a5d64aa9a56ee569a3d99a19a3c86029a1dcd2a9a030f40
  | 7, 16 => 0xacf4fbe3acc344cbac637b96ac3bf529ac3bcc57ac08012babbb8f22ab7e2dacab42051eaafbbee0aaf860f8aaf36980aae5143aaabb0592aab8de38aab538d2aa820f7fa9f95003a9f47719a987160ea9775949a917ebcda8fa0dbca862bd1da84a90f6a82101fba804ecf8a7ce698fa7b5d4dca78974f5a77db8c7a778c454a76199bca7454648a7352dc1a721479da715035ca7147ac5a6ff0d79a6de691fa6ae75daa65571c8a632cacda61de4fea5f1ecc4a5d302cca5c927e6a5695ebba564f102a54b1580a5435d03a51841d6a4f18a74a4bc745ba468f3e0a4626ff5a4490adba3f3bc78a3b74bbea3b71eeaa3a12717a383bf56a33be304a30914bc
  | 7, 17 => 0xb732dc51b72f4b60b72bfc32b6eb0984b645a547b63f02efb62da85bb5e1844eb5ca4c10b5af91d3b5aa49adb58b1f69b5784485b554a760b54a1540b52fe6ddb5151766b4c9c506b4ae3bd5b4a6978cb47bed3ab4728320b43d5ea9b4265a72b41f3c63b4122ae2b403b48eb35f22cfb34c3be7b2a00218b29c2d66b292ea5eb28cc84eb275c1e6b1af7eb6b1a60c98b176d427b16daea2b1514e89b0ec7e09b09a7092b08687b5affef67fafacb969af8ad50eaf7e5c2daf78aea8af2498e4aedbeef0ae45eeb5ae448bcfae43e66cae40f7faae3d2a08ae288fb8adda0e1badcd7a96adbb0c5bad74bff1ad7136f2ad6cb7a6ad642a73ad444677ad1760b6
  | 7, 18 => 0xc1009540c0df4715c09fd083c0222c96bf8fc338bf8928b0bf7262babf6dea7dbf625b31bf1f539ebee9f73abecb0aa5beaad687be9f0fa5be9b4843be937088be672923be4929dbbe16890ebe04ba19bd63b217bd569d44bd189bfabcf03cf9bcd904bbbcc92f26bc7607b4bc4e049dbc3e1591bc1fcf15bbecc5edbbdea910bbdbb2cabbce6b82bbbb2494bbb9d419bbb4f983bb9554cdbb35131dbade97aebab5d615ba9c640eba6ddb7aba606b29ba601c8cba3e134fba3a7919ba1aaad3b9f6f76eb9a8cac8b97a58bbb954389eb9244151b9008a16b8fa157bb8b4c543b88ec8b7b87a7005b86683b3b853a286b802dc33b7da88b1b79c1ddcb791368d
  | 7, 19 => 0xcd029b64cce6e03eccc589d6ccbf29a0ccaf2f41cc32a41fcc06253ecbaa415bcb914436cb5012d4caf5ba38cac05273ca011952c9fd1b09c9f8ee7ac9f3d846c9d81675c966dd57c93668ffc93615f1c928cbe7c900de10c8e2cba9c885a4f9c8833829c85246a6c8122111c775e74ec76ab8eac7309714c722c4afc6e14c64c69e7be3c66c1ee5c631c44cc61b1e54c5f87b2fc5d82793c576664ec50d9204c4d7be61c47ed87dc4359a57c42913c2c3f04a81c3c143e6c35cbd48c35a978dc34759aac2f3dd45c2a56e5cc260275fc24e1988c2440854c23da4f7c1fd94bec1a1f633c18b69a2c158b17ac157bd32c14db770c1438dfbc11499b9c10c93d2
  | 7, 20 => 0xd6b7954cd69eb6ddd6827ea1d64c4e03d647910fd64732f5d631ba0ed5cae496d5b41e40d59a8a9ad594f5cbd573dae1d5443201d5340983d52c7513d5220327d51fedbcd4f171c4d4f0f799d4ada4aed475a5e5d466f399d4138bfad3fcff7dd3eac63ed3cbe778d394c8cad388e184d35d4250d3571d07d2f50777d2b65212d25fdb2ad243bfa0d227a095d222218ed1f4f67fd1d4b423d19abbccd17225bbd12654edd1256833d0f3126dd0a665b9d06fa9abd01d5aded012d5cdd008a737d000bef7d000b71fcf73c5f6cf6ae6fbced1b316ce7e9b12ce43ae61ce317d5acdfbffc3cdebb28ecdc18071cd7fbe86cd3ae17acd286b2bcd2585cccd197cd1
  | 7, 21 => 0xe178769ee152886ee0e4ad7be0e0bbd7e0addcd6e0a57a9ee057fc0ce02e78d6e01d51f1df739b43df6ad04adf541160df476871df138139deec8b08dee4c313dea768b3de9849e3de62cc22de4dbcd2de486e55ddf7daf6dd926bb2dd82a33bdd4c907edd29ad5edd244168dcc2d6ebdc56894adc0d1a39dc054a56dbea5838dbb4332bdba90328db41ab40db3dab48db31ed0cdae88803dad4760ddad423eedacbece6da4e3c2ada1a3f7ed96a2915d95b6233d8efac19d8df48fdd8b666fdd8ac13ecd83420ded823951fd80f767ed7f0ecd4d7ad4458d7a0e62ad7899138d74ed51bd73f0427d734ab98d719f753d6f28fdcd6e1b064d6d8e7e8d6d828a2
  | 7, 22 => 0xeb874b40eb607d24eb535dafeb44c916eb1d37caeb1a9bc8eadc87a5ead8cca8ead47602eacca4d1eaa78c21ea6043fdea5d0618ea181b8be9f1eafae9c4d5cfe97f9331e964c3aee94bd022e8c7fbc5e8bab8e2e8764198e86cf0ede8614119e8537937e7fc7670e7f71fe2e7e58adae7db55e2e7c7a543e7bd6f55e7566ab9e72c0a9ce71705cde6b6f618e6aaed47e645392be63e8d6de5f37bbee5419b8be53549fbe525853ae50cd6afe4966ad9e4386609e42f31a7e42d1ab6e414a759e3b83e5ce3879866e356b114e3518b52e2d32023e2d0f16ee2c0314fe2a82170e29557f5e283c095e27b5cc0e278fb6ee26d9beee23a18e3e1c1513be1b9431a
  | 7, 23 => 0xf50dc04cf4fbad49f4fa1d32f4d2a7daf4b893baf4b303e2f49f418ef488d54ef47849c7f47712f4f4668ff9f4211c37f41c0488f41465ddf3a8a818f396896af39639ddf37209e4f3031826f2d7cacef2ccc65bf2ab5983f276b0dbf22bae07f21bf636f21939acf1fe0360f1e257c1f165d328f153f5cff1448c39f136cbbdf1167821f100029ef0e4d49bf0be3d76f0ba83bff07522b8f05897d3f015cc17ef95be8def8df65bef7db586ef57b8faef2c4c96ef19bf5feefe4131ee343295ee2ae944ee28865dedc90ab4eda01207ed2d3eceed105b43ecf6989eec99ef6dec39337dec309f4aec1d97a3ec15bfe8ec0546f3ebbb66bdeba52384eb9e1ad9
  | 7, 24 => 0xfd1304b1fd03f230fca6220bfc02cecffbfcccbffbfba3a5fbe92245fbc1bc8dfbafb367fbadfa39fba57992fba33aaefba0428cfb870272fb793a90fb62f4eefb5bab6cfb50f6a5fb350750fb2e4632fb2abd33fb26bad0fb208967fad3ffe0fab0dfb1fa9321d7fa5d4e62fa33b007fa2bdd19fa11d0d1fa0187f4f9f57b6af9a363a4f964d1c6f95b18eaf9552142f93a5051f935f608f9208f7cf9008fb6f8ffd0fff8ec2452f85feedbf82530ccf821a1bdf7ce0057f7c43d1bf7813a1af75b3d8ef72f125df6da13f8f6d937f4f66671a5f65e2a99f635a2a4f62b4b74f61f6178f5dbf51af59c783ef573c6caf5471d38f545a6acf5373f08f535e655
  | 7, 25 => 0xffff0634ffa3ee39ff4a5af6ff0d80a2ff0a3806fe69f639fdd8b0defdc2280efd90ee05fd8afa16fd83067ffd6ada13fd682a30fd676c26fd1ace05
  | 8, 0 => 0x1d42c60e1d3ebfa81c3bd1d81b9b06e31b96e86119edd2a919728323196939d2194d07b418ed5c08189246be179ba56817237154169f5cd9168319a41658ec56159b56a615303b8814f312d41439cce413ec0a3313b478a2128177ed126f593f11f546a61106cdc7108a8de8108a262d10739a89106602d20f970d4b0eccb7400eb2ba8a0d4c5b2b0cda57470cd4669f0c11c00d0af1fed60aeb16150a5133e109efeca509d69a7109c8d28f0970372308cb2a350801277907e6419707a38906075d3abb06940e550626d89105c078cc058c8cb80544cdf604be9b5d0499b2c102f5fddb02c7e1c601dd076b01c0cf2f0185e19d01737d8800f26ece002f4827
  | 8, 1 => 0x4514c0b443cfd02243cc419642de0743417604ab40b9cff8409f8ab43ff1a89f3fe16c1f3eca17bc3e22f7d83da3a9703d88f5423d7b1e3a3d41059b3cc117773c5cd0913bcc4b8e3b8c25f93b6b92a33aefec363aa5adab3a9cdd1a3889bf72386dc675380b1a5e37fc88ca376a4f6936fa74a835a8333934d1c21a34bd92e334bca48e3263f9b831c32ec3315f0dca30a6803d3092a0e22ff00c9c2f55b7b22f21b87a2f1583e82ea7d59d2d7c3bfb2d6782ad2cf45da32ceb381e2c8995d12aa950482900b4f728f2496d28a5bcb426dddbc7259565192572009524c639ab248349f223937e8522f2b39022b3913a220a9a9b2205790021d460ea204508b5
  | 8, 2 => 0x70f1504670227bd66f36b6b86ea16f056e04382c6d7b8cdc6d6ed5cb6cb455396bf5ec266bd02c766afb3f026ad542766a20792e6a0e5a806874221a679b211f67360e8c6722ad0067108e5267103ec5664a2e4d6438425e63e033f763e020e460f5b6426091d258608a602b6013f4555faaa4325ebd6c475db7a25f5d3edab75c5597f65b7badac5a910ab556cff38d563a36375619d07f55fdc57d55da718053fc1e2653fb90b353ebb6ee5391b86c533d435d52d41b9452b2351451bfab7251a2f1b550c1bb7d50ba5f8b509f8ca34f2308104dcff4e94ca3de694a0c99e049d837ae49c137dd48be36e948a30f484749554c470ecdb246cd9c50455fb1d0
  | 8, 3 => 0x9244de83917f8e9790dec3a29094369190761323903af60b902d5b0c900cc7b68faa1b9f8f9730f68f0950aa8f0252678e3118c78d8425078d452c7b8d29a2818cac4f718c5ba5cf8c0b847c8b3625d88afce0bc8a7a9a9d8969c355895dd9a188c8f86088c3fb858899f1fd881c49d68646d6de85db4289859d96c68513d73f84fccbd184689b4d83490ab0824f20f6816c4ed8810644fc8077f719801c3ae380067e947f2d59fd7f1e4fa97dd7bdf57c3a52057bdc910e7b7c8fb07a98c0657a7938dc7a076bf27985c09778e4f5a276b73a4776abcfae764401fc75a33707752fd48174e1c74f73e927a1739f2b3972f58c2c71e3fb2171cfa26f71a8d4f0
  | 8, 4 => 0xb535655eb35ff266b275c1e6b141b29ab0b06ff8aff87daeaf8e44b8aeec9bcaae08364cadf62d26adf473f8adcd7c31adb8d1c0ad7136f2ad70b361ad1f9a1cacd99b96ab8e1314ab7128a0aabb0592aa6baa8ba9536d8da92e1f67a8aceb64a7de7870a77db8c7a7787976a70cc526a5ef21d7a5dd0329a54e664ba3ac4ce7a304b735a184c90da156df129ee8568d9deb9d439ddb52d89d3b975e9cee05e09ca6bdbc9c4dfd449bea8a5f9bce994c9b0e75849b0132a19aa7bad89a8d182a9a7af97c99f9d8c39972845b98fd6fd79839f57d97a2ad88979476b89790a9e097181da9967edfc896608734964fc4fc95feb81b9542aab194dbd1b49492ddb2
  | 8, 5 => 0xe72b167be6527f1ce59e6d1ae5856fa9e5685c65e4386609e3cc9162e27df1c3e2295a12e183f5d5de2570bcddf5fcc6db747efcdabcacbbdab6ff36da067d68d80e38fad69e5019d5f72ec6d4b5a9d7d45050ead4034cd6d35f5289d304bc80d2c7c583d1c37e0ed111535acf54f589ce16f6e3cddc3d11cb78c448cb694c08cad7f953c9d81675c92fe007c9123a57c90dcec6c7fd48dcc66c1ee5c6579413c638f60bc5af49adc5742e9cc5547d17c3753fb4c2d474bfc2157f87c1ad5ec7c169a7a0c026c9e4c016ba9bbfd6d0e9bf75efa6be620e8cbd880469bd541193bd4946fdbd15572dba2b822dba11faf3b9a45e1db7acf0edb6b375dab5c668b8
  | 8, 6 => 0xfffdfc59ffb3f673ff257e59ff0a3806fdf4a2a0fd1304b1fbadfa39fb8cf931fb1f7172fab21684f98cef47f8ec2452f87f3071f8350b36f6b22f67f6b00b97f63e7977f4da989ff452118af3c7c4c5f26d989ff1dccc71f198da04f179c596f029aa86ef2e9b0feecba126ee9b0dd6ee18b783ece046c1ecc677f9ec4ae460eb8687baeb7d2b56eb6b0ca8eb406b8feace13c6ea5d0618e9e3dfc4e9877a69e9430aa7e8a202a5e892c0b4e78c552be76e1fb8
  | 9, 0 => 0xf9554771f61649e1ee12c54deab44034c43bc065bc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e1879562a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ffffcccccccccccccccc00ff00ff00ff00ffffffffff00000000ff00ee00ff00cc00f0f0f0f0f0f0f0f0cccc8888cccc0000aaaaaaaaaaaaaaaa
  | 0, 1 => 0x999999999999999900000000ffffffffcccccccc33333333ffff0000ffff0000aaaaaaaa55555555ff00ff00ff00ff0066666666666666660000ffff0000ffff
  | 0, 2 => 0xff88ff88ff88ff88ffffffffffff0000eeeeeeeeeeeeeeeecccc888888888888f1f1f1f1f1f1f1f1ffff0000cccc0000ff00ff00ff00cc00cccccccc00000000
  | 0, 3 => 0xeeeeeeeeeeaaeeaaffffffff11111111ee00ee00ee00ee00ff00ff00ee00cc00cccccccc888800005555555555555555eeeeeeee00000000ffffaaaa00000000
  | 0, 4 => 0xeeeeeeeeeeee0000ee88ee88ee88ee88ffffffffaaaaaaaaeeeeaaaaeeee0000ffffffffaaaa0000cccc8888cccc8888fffcf0f0fffcf0f0ffffaaaaffff0000
  | 0, 5 => 0xcccccccccccc0000ffffffff000055556600660066006600cccc3333cccc3333ffffcccc00000000cccc0000cccc0000aaaa5555aaaa5555ffffaaaaaaaaaaaa
  | 0, 6 => 0xffcc0000ffcc0000cc88cc88cc88cc88cccccccc88888888ffff1111ffff1111eeee0000eeee0000ffffaaaaffaaaaaaaaaaaaaaaaaa0000ffff000000000000
  | 0, 7 => 0xffffaaaaffaa0000ff11ff11ff11ff11cccccccccc88cc88ff99ff99ff99ff99ffffaaaaffffaaaaeeeeeeeeaaaa00003333333333333333ffccffcc00000000
  | 0, 8 => 0xffff0000ffaa0000ffaaffaa00000000ffffffffff880000ffffffffffaa0000ffffbbbbffff0000aaaaaaaa000000000000000055555555ffffffffaaaa5555
  | 0, 9 => 0xfcfcf0f0fcfcf0f0ffffffff333333333333333333330000ffff0000ff0000007700770077007700ffff8888ffff88888888888888888888000055550000ffff
  | 0, 10 => 0xffccffccaa880000ccccccccccccccff0000000000ff00ff33333333332233221111111111111111ff00ff00ee00ee000000ffcc0000ffccffa8ffa0ffa8ffa0
  | 0, 11 => 0xffff3333ffff3333ffff0033ffff0033ffff0000aaaa0000000000000000ffff11111111ffffffffcccccc88cccccc88ffccffccffccffccaaaa0000ffffffff
  | 0, 12 => 0x33ffff0033ffffeeeeaaaa0000000033330000333300000000555500005555ff00ee00ff00ee000000333300003333aaaa0000aaaa0000ffffeeeeffffeeee
  | 0, 13 => 0xffee0000ffee0000bbbbbbbbbbbbbbbb2222222222222222eeeeaaaaeeeeaaaaffeeffee00000000cc88cc88cc00cc00ffffcc88ffffcc88ffff0000ffff0055
  | 0, 14 => 0xaa88aa88aa88aa88ffffffff00330033ffffaaaaff00000000330033ffffffffffffffaa00000000dddddddddddddddd4444444444444444ffffccccffffcccc
  | 0, 15 => 0xffffaaaaaaaa0000ffffffffffffaaaa0000eeee0000eeeecccccccceeeeeeee00000000cccccccc00ff00ff00ff00cccccccccccccccc88ffffffcc00000000
  | 1, 0 => 0xffffff00cccccc00ffff3333ffff0000ffaaffaaffaaffaa1111ffff1111ffffffff0000eeee0000005500550055005500000000ffffffccffffffff33330000
  | 1, 1 => 0x77007700770077ffffeeee00000000f0f1f0f1f0f1f0f1cccccccccc00cc00ffffff880000000000ff00ff00ee00eefefefafa00000000000000005555ffff
  | 1, 2 => 0xf8f8f8f8f0f0f0f0ffff8888ffff000000000000ffccffcceeeeeeaaeeeeeeaa00ee00ee00ee00eeffffffffccccccccffff0000ffcc0000ffffffff0000ffff
  | 1, 3 => 0xffffffff0011001100000000ffffaaaacccccccccc88cc000033003300330033fff5f0f0fff5f0f000ff00ee00ff00eefffffffffcfcf0f0fcfcf0f000000000
  | 1, 4 => 0xffccffccffcc0000ffffccccff00cc00f0f0f0f0f0f5f0f5f0f0f0f5f0f0f0f5cccccccccccccc00ffff0000ffffaaaa00000000ffff00000000555555555555
  | 1, 5 => 0xffffeeeeccccccddccccccddeeeeaaaacccc0000ffccaa88ffcc000000000000333333333333333300000000ffffffffffffcccc7777777777777777
  | 1, 6 => 0xffff333333333333ffffff88ffffff88ff880000ff880000ffffffffff33000000000000ffeeffeeffffeeeeffffccccfdfdf0f0fdfdf0f000000000eeeeeeee
  | 1, 7 => 0xffffffffeeeeeeeeffff000033330000aaaaffff0000ffff3333333333333300ff00ff11ff00ff11cc88cc00cc88cc000a0a0f0f0a0a0f0fff00ff00ff00ff33
  | 1, 8 => 0xffff0000ffff1111ffffffff555555555555555500000000aaaaaaaa88888888cccccc00cccccc0003030f0f03030f0ffff8f0f0fff8f0f000005555ffffffff
  | 1, 9 => 0xcccceeeecccceeee0000cccc0000ccccaaaaaaaaffffaaaa00000000aaaaaaaaffaa0000ffaa0000ffccff00ffccff00ffff0000ffff00333333ffff0000ffff
  | 1, 10 => 0xffccffccff00ff00ffffffffcccccc000000cccc0000fffff5f5f0f0f5f5f0f0ffffffff00000033ccccccccccccc0c0fcfcf8f8fcfcf0f0ffffffffff00ff00
  | 1, 11 => 0xa8a8a0a0a8a8a0a033330000ffffffffff00ff00ff88ff88ffff888888888888f0f4f0f4f0f4f0f43333333333773377cccccc88cccccc000000ffff0000ffaa
  | 1, 12 => 0xffff333300000000ffff5555ffff55555555000055550000f0f5f0f5f0f5f0f5ffffaaaaff00aa00ffccff88ff88ff88ffffff0000000000fefefafafefefafa
  | 1, 13 => 0x3333332233333322aaaaeeeeaaaaeeee0000aaaa0000aaaacccc0000eeee0000ffffffffffaaffaa0000ffee0000ffeeeeeeccccaaaa0000cccceeee00000000
  | 1, 14 => 0x33333333333333ffffff2222ffff0000cccccc00cc00cc00ffffffffeeeecccc00000000ccccffffffaacc88ffaacc88fe00fa00fe00fa00ffff0011ffff0011
  | 1, 15 => 0xffaaffaacc88cc880000ffff0000ffccccccccccccddccddeeeeeeeeaaaaaaaaffffffffbbbb0000ffff0000ff880000ffffffff00004444ffffffffa8a8a0a0
  | 2, 0 => 0xf0f0f0f0f1f1f1f1ff00ff00ff11ff110000ffff0000eeeeaaaa8888aaaa8888f0f0f1f1f0f0f1f1ffffffff000000553333337733333377ff00ff88ff00ff88
  | 2, 1 => 0xeeeeaaaa5555555555005500ffeeffccaaaa0000ffffffffcc88cc88ffffbbbb00000000aaaaaaaaeeeeeeeefca8f0a0fca8f0a0ffffffff00001111
  | 2, 2 => 0x3377337733773377ffeeaaaaffcc0000ffffffff11115555ffffffffff88ff88ff88ff8800000000cccccc88cc88cc88ffffffffcccc0000f4f4f0f0f4f4f0f0
  | 2, 3 => 0xff33ff33ff33ff335555550055555500ffaaffaaffaa0000ffffccccffffcc00aa22aa22aa22aa2200000000ffffffaaccccc8c8ccccc8c8ff88ff88ff00ff00
  | 2, 4 => 0xffff0000ffff3333ff00ff00ffaaffaaddddccccddddccccffffbbbbffffbbbbffffffccffffffccccccccccccffccffffffffff88888888aaaaaaaaaa00aa00
  | 2, 5 => 0x55005500ff00ff2222222200000000ffffffaaffffffaaaaaaaa00aaaaaa00ffffffffffffff00bbbb3333bbbb3333cc44cc44cc44cc44ffffff00aaaaaa00
  | 2, 6 => 0xffffff0055ffff005533333333222222223333333333003300ffffffffffccffcc3333333377777777ffffffffffeeffee0000ffff0000ff00
  | 2, 7 => 0xaabbaabbaabbaabbffeeffeeffeeffee000000ff000000ff4444444400000000ffffffffffffffaaffffff00ffffff00ff55ff55ff55ff55ffffffaaffffff00
  | 2, 8 => 0xeeeeeeeecccccccc000000cc000000ccff33ff3300000000ffffffffffff8888ffff000055550000ccccffffccccccccffffccccffff00005544554455445544
  | 2, 9 => 0x4444000044440000fffcfff0fffcfff000000000ffffccccffffffffffff3333bbbbbbbb3333333300007777000077770000ffff00000000ffff4444ffff4444
  | 2, 10 => 0xffffffff0000ccccffff5555000000003322332233223322ffffccccffff88885555555544444444ff00ffaaff00ffaaffffffccffffff00ff00ff00ffffff00
  | 2, 11 => 0xffffffff44444444ffaaffaaff00ff00ffff0000ffffccccff00ff33ff00ff33ffaaff00ffaaff00eeeecccceeeeccccffffffffcccc8888ffff5555ffff0000
  | 2, 12 => 0xdddddddd0000000011111111333333330000cccc000000000000000000003333000000003333ffffeeeeeeeeee00ee00ff00ffccff00ffcc3333222233332222
  | 2, 13 => 0x5555ccccccccddddddddffffcccccccccccc0000000000330033ffffffffff33ff330044004400440044ff330000ff330000ccccccccccccffff
  | 2, 14 => 0xffffffccffccffccaaaaaaaaaaaaffff33337777333377770000003300000033ffccffccaa88aa88ff55ff550000000000000000ffaaffaaffccaa88ffccaa88
  | 2, 15 => 0xff00ffffff00ff00ffffffffffaaff00eeeeeeeeeecceecc8888888800000000bbbbbbbbaaaaaaaabbbb0000bbbb0000ffaaff88ffaaff880000000000cc00cc
  | 3, 0 => 0xffffffff222222223333330033333300ffffffffaaaa8888ff00ff00ffccffcc0000ffff0000ccccffffff00ff00ff00ff00ff00ff33ff33ffbbffbbffbbffbb
  | 3, 1 => 0xff55ff55ff00ff00ffff2222ffff2222eeeeeeeeeeeeaaaaaaaaaaffaaaaaaffeeeeeecceeeeeecc0000000011111111003300ff003300ff0000444400004444
  | 3, 2 => 0x11115555111155550000005500000055ffffaaaaffff8888005500ff005500ffffeeffaaffeeffaa00000000ffffff00333333ff333333ffaaaaaaaa22222222
  | 3, 3 => 0xffffffffbbbbbbbb000088880000888800000000444444443333333333ff33ffccccddddccccddddaaaaaaaaaaffaaff0000111100001111000000ff00ff00ff
  | 3, 4 => 0xffffffff00550055ffffeeeeffffaaaaffffffffeeeeaaaaff22ff22ff22ff22ccddccddccddccddaaaaaaaabbbbbbbbffeeffccffeeffccffffffffaaaaaa00
  | 3, 5 => 0xccccffccffccffccff00ffffaa88ffffaa88ffaaffaaffaaff00ffffff33ffffff330000ffff0000aaaacccc4444cccc44440000ffaa0000ffaa
  | 3, 6 => 0x5555555555550000ffffeeeeeeeeeeee0033003300ff00ffffffffffaa88aa88cccccccc44444444bbbbaaaabbbbaaaaeeeeeeeeeeeeccccffffffffffffffcc
  | 3, 7 => 0x550055aaaaffffaaaaaaaadddd0000dddd0000ffffffff0000aaaaff00ff55ff00ff55bbbbbbbb00000000ffeeffeeffccffccffffccccaaaa8888
  | 3, 8 => 0xffffaaaaffffaa00ff44ff44ff44ff445555444455554444ccccccffccccccffffffffff000000ffcccccccccccc8888ddddddddccccccccaaaa2222aaaa2222
  | 3, 9 => 0x11111111555555551111333311113333ff00ff00ff00ffffffffffff00003333aaaabbbbaaaabbbb000033330000ffffffffaaaacccc8888ccccccccffffcccc
  | 3, 10 => 0xff550000ff550000ffffffffffccff00ffeeffeeffaaffaa0000333333333333ff55ff00ff55ff00333333333333ffffff33ff00ff33ff00ffffffff55550000
  | 3, 11 => 0xff33ff33ff00ff000000000077777777ffff0000ffff5555ff00ff00ff55ff55ffffffeeffffffee0000000088888888ffccff88ffccff88ffffffaaffaaffaa
  | 3, 12 => 0xeeeeee00eeeeee00ffffffffffffeeeeffccffccff88ff88ffff0000ffff00ffffaaffaaff88ff880011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x6070041b00281018020481540e0a0101834a0c05008120e506028041907a86018170105542c0a0105428a04060081e05502030141307a8482202080014180a0103c1ca0a0103400085060080c0b02a81014020482140e02030000aa040180802005
  | 5, 0, 1 => 0x2008580002a8101802048b54080c0107412a0a010b0000e515844042a0028601402030a54180a0106412a28050084e0650600832260028941402120194460a0105444a18108280c005060081a0002a88014020f81943c0c050081ea04060083a0f5
  | 5, 0, 2 => 0x20307c0207a88014021e801408021989800a04060f0040f51d828043a03281018170103d4080a010a472a381b8086c00506028040d0d2810180a0103d4400a010546aa041a028040f502028043307a8c81402030c546011010bc00a2e050080c295
  | 5, 0, 3 => 0x1014020782140802030a40aa0a01018520e506028040b1ca9001402030a54080a010b034a0a01018160850382804001ca8440410150014080a010cc12a3f050080c005
  | 6, 0, 0 => 0x20280406001458080c2813c0c0060b06004060001589c0c05008004d6101301402030018180203000960e602128181701055814020a864920861282804060012188e46050080c006060f804060003984a37050080c426228302e02030018880c05008003960210c1402000e58180a0110872416
  | 6, 0, 1 => 0x602804062c0698080c010746a00612830144f031098760a01018620e60615c1402030018081701000720860203014022b0018400a0101800556020307c13030018080c050082a0f61183014020d0e58080c0500800546020302e020014d8080c1082800396020302e022494d8080c290086a006
  | 6, 0, 2 => 0x10007205040398086005008664960b0c004060d0158465f050080039602178140203001800040500858005020082a1d248218180a0107c0c426020d014020a9258081701054660060205c0415199258ba0a01018005c60602804152496d8080c05008b400602030b2021b06980812088080c006
  | 6, 0, 3 => 0x21a414021500180868050080c0060202804001c99d8180a0119800396158302202030018be0a01000ca0e61182804060019180863010cc0c00602028042c001898080c0b808b40060208004060d0158760a01184720e6118303802030018083b0101862056021480433030018080c1f00892536
  | 6, 0, 4 => 0x1b8280406001d18085f01000ca0563983014022d0018083b0118472056020280472388218e00a010a8340e6021bc1402000e58080a011b8da0860203014130d0e583c0a010cc0c00602028046c030c58d637050080c0061c0dc14020a801804190e818000861a0280419030018080c2c808d4006
  | 6, 0, 5 => 0x616470021b0018080c05008ee53606028047c001ed840180500800396020d0041d030018080c01018007a60203014023c8018f037050080c006060083a060016d80802030000a4860602804191b0018500a01018005c606008321d000e581838050082a7763b17814020300184075050080c006
  | 6, 0, 6 => 0x20300415130018080c010544c496060280406002059000c0101800056020307c020a92582c7f050080c0060f0301402030018fc30050080c31602028043d00021818020a9240a0e6020846e0a000e58300a01000720860605c04190300180870010a8340560f0d01402030018080a01018347d6
  | 6, 0, 7 => 0x458302e02030018080c01018008a606029124f030018180a01000728860c03014022d00180837050082a496060f804190300190e0c05008200061d8e01402031858088601018000560621404063b8398140203001080e60220c1402000e58080c01018ee826020ec1402030a58080a0105466776
  | 6, 0, 8 => 0x2030144f0a9258460c05008003960c03014020a9259240c05008360060500866001c839924910500820006128300406188158080203001080560203014020a8259200a0101800486060080c004783991c0a0101800086170300406000158080c052340c0061002804064600186002030000a5c6
  | 6, 0, 9 => 0xf0307c02030018080c4d8280c1a6020300406002699320c052600c006020292e060002191c0c0500800396022581402000e586e0a0101800956060280406059058080a010cc0c1a60500832060d0218089105009180060203014024a12586e0a010640c006060080c00498398760a0101800886
  | 6, 0, 10 => 0x129c01402151098180a01018345b60b0c01402518018080a09818000860c0280406309919440a0101800a160602804190d0e582c0a0101800a06471c014021500193e0c050080c006060080c0002a798180a278640c0060200866001c8158080c050093a006020300436002718fe0c050080c006
  | 6, 0, 11 => 0x20301413000e58d60a0101800086060080c42029058300c318080c006022981402150018080a0128c000860b8080c00040398084c05009460060203014a503001808020e81834086020800406000158080c052900c006020d01402030698182105018000e60b0941402360198080c0525c00396
  | 6, 0, 12 => 0xf03014020d0e58080219874004961183004060d01587037050080c1a6128301402568198080c010743439602028044929821808ac050080c00649030a402080018180a0103400ab627028040055021952120500820006020309e1d030018080a01055500860c030041d03001860a7050080c006
  | 6, 0, 13 => 0x22c81402008018186b0500800396020800602030018700a010cc0c00649030041d080018080a01054928460211c1402030698080c052c40c1a6050080c00042c18140203000e8086060280406002bd8080c050095c006020280406000a58180a010e80c0060605c04001c839814020800010ab6
  | 6, 0, 14 => 0x203004150023d8080c01054928f60203170020300182c18050080c1a6020dc14020a9dd82cb70500800396021c0140200801808b65a8080c0063b0301402030699680c0500800396060082a1d248398080a01018007d6050080c00338398f00a0101800086060082a19248158180a0101800b36
  | 6, 0, 15 => 0x20307c02030698080c05008e46e606008cc06000158080a01168000863c0301402000e58080c088080c1a6021646e021b00187602031840a0e60500832060021185c0a01018c26460203014060d2e58e60c050080c1a6378280406000398180a0100072b060602804001c9d18e63b050080c616
  | 6, 1, 0 => 0x202804151118586e0a01000720e6022441402000e584a0c050087a426108dc1406000398080c010745e0063c1c01402150018180a011c8e20e60203176020300184a83050080c42606028046e368398180a010546a4260b0c014020a9258080c2c809740060202804001c9458080c0105492936
  | 6, 1, 1 => 0x60289e001c8398080c011c8e20561006004060001582cbe0500800396418280406000398080c011b8da056060e02e02030018080a012f400396020301402002f1818020c81800936060440406080018140219818005b6359bc140203001808020e81800846050083233000e5814020d0e4100e6
  | 6, 1, 2 => 0x2031821703001814020300010c065f83014020c9258080a010cc6c0060217c14020d1958080219874003961d8280406080c58080c050080c0f6020083439028218300c050080c1a606028043d00039814020300010956020280406189918081701054000860c0080c0002821808170105492086
  | 6, 1, 3 => 0x205c0433030018180a010f400426020309e001c8158180a01000729560c03004001c815808630101800086490ec1402081858088301018000560202804060d12182c30010740c006490082000028218086005008446165f8301402083118080c0b80986006021480406000218080c0500072c26
  | 6, 1, 4 => 0x2030c602000e59000c050080c1a6000101402030a54e00a010645400602030a402000e581846050087a0060602804001cb0181802030000a8860c02804060017183c0a01018000860b1741402000e598c0a010198a086020d01402030018080a01184726461283014020302d80820010740c006
  | 6, 1, 5 => 0x50085400310399000c0100072056128801402000e580886050080c1a61c02804060d02183c0c05008003960203194021b0018460c0101800056010cc0c00028398180a010186241602030041d000e58086f050082a496630301402628e5808c9050080c006020280400640e5808c7050080c006
  | 6, 1, 6 => 0x680ec1402030c58088601000720564017c14020300185c0c050080c1a6021c0041d150018600a01018345c6170ec1402031858080a0133c00ce6060082a190e9258405d050080c00647030040600015808703180854006022580406000158180a010199acc6020f8043303001808cb05008b4006
  | 6, 1, 7 => 0x20d07c0203001818020e818340e60203014d1030018080c4b8180005602008540002989818020c818340560b0a01402000e58080a01054ee086060282606000398080a0101834846060e014020d0e58ec0c050080c006378280419030019a020050080c1a6060e0144f030018180a01018000b6
  | 6, 1, 8 => 0x20302606000158760a01018c29e60b1301402030698300a010cc0c006020300426030018080a0100072d56020307c020300180883050082a4960203014d40d0e58080c01018348f6698301402030018407f050080c0060602804a30003984a0a0110872086021640436000218080c0513da4006
  | 6, 1, 9 => 0x50082a332483987037428080c0060203014132494d9060a010640c006118ec1402000e59240a010cc200060602804002c0e58080a0101800d860203004060d24d9a00a0101800486060280449298398180a01018349e602031ae02618018080a010cc343966b0301402080018180a01055500e6
  | 6, 1, 10 => 0x4703014020a9258767f050080c0060220ca4020300181802080000aab60208004001c8158083405008343960203014db030018080c01124a6056050080c00288398080c050080c096270300400550158080c0500800da6220301402030698080c01055500560203014026c80182c300100072056
  | 6, 1, 11 => 0xb02804060a00180883010740c006060280406068018080c053800cdf606028045a0003980817010183408648828040600039808370b8080c0060602804001cb79818dd01018000e6060e10a02031dd81802030000ab060b3701402030018080c108280c1a61d97414020310989c86050080c006
  | 6, 1, 12 => 0x23981402728e58080c0b80834396020319402460018080a720180008602031ae021b0018080c0b93c0c0060b38c1402030018300c0b8080c00602031c402030018bc0a01018000e63b0dc1402030019c20c05009460060203014020003d80007050080c00502030140207925808020a8cc92056
  | 6, 1, 13 => 0x60280466030698460c010740c00647030c6020300184a0c290080c426020280406003a9804330e818000e6490302e02080018080c0504c2a4961288014020a8198080a01000727d6010646606000158083b05009d206605009d0060002182ce70500800396010183405040399522b0500854006
  | 6, 1, 14 => 0x50080c61320398080c0500800ef60613c0c000283991c0c010740c0060605c0415000398080a01019dced60605c04152483981402033b0000e6260280406001718080c0b80918006758801402030018080c05390003960003014020302d40802032f4000560202804060d19d8180a03001840e6
  | 6, 1, 15 => 0x2030c602110019240c088082000606084700a030018185201018000e602030044b0d0e5808021981800936060282619030018080c1f008343960b0a014020a81989c20050080c006170301402030018186b050082a496023c01402030018086f050080c1a60600834390283984a0c010740c426
  | 6, 2, 0 => 0x20dc14020d0e5808211b8280c1a6548c01402178018300a01018340860b17404060001583037050080c0063f06014020318580802031840a64606028041524ac187618050080c31602031e24f0300180811010185400602030041d110018186301018000e606008321d030698080c0300184056
  | 6, 2, 1 => 0x7a03014020d8018180a01018009e6490dc1402080018080a010cc003960500832001c8218460a01018440060602804001cbcd83c0c0504c0c006023c81402150018080c098740c0060602804192494d8080c0535000396060080c0002b018180a0105432a860203004060023d8e0380500854006
  | 6, 2, 2 => 0x50082a19199258080c088085e006128800406000158700a01018006760203014021e86983c0c010180005602030144f0d0e58300c050083439602030b2027a80198c0c010198a0560203004060024d80883050080c1a6118ec14020a8198761805008c2396050080c002d8219240a0104034086
  | 6, 2, 3 => 0x10180a0103d4080c0513d180060f03014022494d8180a6a018340e67c8301402030019f00c0513c0c0060602804001c96d8080c0107492536378e01402030018080c0500800f7649030144f080018080c010543aa86023d81402000e58180a01018348861183014024e8018080c050083e496
  | 6, 2, 4 => 0x20082a330e92591c3b050080c6160202804061600181859010d8000e60205c0406000219000c05008343960500866060d03982c0a01230540060b0a0040600015818020e81800b067d8301402000e58180a01054ee0e60b0c02e0203001808fa0b8080c006020083a001c821808340500800396
  | 6, 2, 5 => 0x200866060d01580820053440c0060b0c022020300180837428080c7760221814020d0e58180a0105420c463b0280406000218460c01000720560203014027e8018703705008003960602804fc030c58080c6a01834056108e06e0a0300185c0a01018340864703014020306984a02031080a086
  | 6, 2, 6 => 0x2030c6020a9258090001018000860b0ec14027e0199005f050080039602030a4020a92580811010180008601064661d0300184a0c011087205602028042a0d1898180203000b00561197c140203001808470500800396398280406000218080c0b80800396063fc1402080018080a0101800fe6
  | 6, 2, 7 => 0x203015030300181852010640c006810301402030018080c0880800396020301413030698e60c05008003960f03014020a9258080c050082a146021c02e02150018080203000960860b0601402000e58181701054320060605c04150c9258083e0101800086118ec0406000158080c0500801016
  | 6, 2, 8 => 0x61ac1402030698e002150000a0e6020320c02030018140203000fa0e6021c02202150018086f050086c006020280406004158082005009b2006730280406728398080a0105455046020300400258e584a0a0101854316020301402518698181701018340e6020307c02000e581863010640c006
  | 6, 2, 9 => 0x602804060d1d182c0c050087a006038280406001718180a0101a14cc60602804100d2ad8fc5d050080c42602030150903001808200500834396840301402030018180a72018000e6020ec1402188e58080c0541c0c0062703014020d2a9808200513c0c006020301402371b582c300500834396
  | 6, 2, 10 => 0x602804060043d8080a01018345164702804330300189c8605008003960218014021541198c0c050080d0e60f030041d030018190d050080c0063c03014020306980802030000a7d6490301402068018ea0c050080c00686030140208001808e601019ca056858301402000e58180a0101834b06
  | 6, 2, 11 => 0x20302e021e8018e6cb050080c006020301402360d98080a010900c006050083233030698180a6a018000e61b82804060d0398080c05008b41a60602804150c9dd80891050080c1a6548280410150018000406028040950202804001c9218083b05008b461612828043303109814020a924100e6
  | 6, 2, 12 => 0x888301402460018080c6a018000560202826330300185c0a0101800086020301510030698180a27818340e6400301402000e58600a0109c0c006020302e0236019808700500858006021781402030698000c050081a005020082a490282182c07050080c0060202804065e86980847050087a006
  | 6, 2, 13 => 0x10740c00040398180a010640c1a602128144f030018680a01018000e61d8600406308158760a010640c6161002804061a80180419030000a0860203014060d3098088501018ee08602008661d0306984a0a0101862086020301402890018080c0500950536022181402000e58700a0100072086
  | 6, 2, 14 => 0x1291c1402031098080a01054927d602028041519aa18400a0101800416680801402000e5a280c898080c0061c02804060014580802030011e0860b1741402030698d60a010cc0c006270801402000e585c0c0500800396020309e060d0158180a01018349561802804001c9718300c0101834056
  | 6, 2, 15 => 0x60080c002d8159240c0104034056020ecc602031858085f05008004d602458140203001a2a0c050080c00602030a40203069818020c800720560602804060d3018080c42808ee3960202804332494d84a0c0500862396020d01413030018080a01000728461d828040630b0182c28050080c316
  | 6, 3, 0 => 0x203004001ca3d8080c010740c1a6020ec041d031858080c0b808dc006020080c0049821808340101800056050086606002c18f00c05009860060203014130300192238050080c006060083a001c8398080c2c8080117602030c602030698080c050081e5360c32c1402030018140203000109e6
  | 6, 3, 1 => 0x50080c42041058180a01000729e6020d014022494d81838050082a4962f0e014020300182c4c0500800396260280406000c58083b0605c041560203014025180188e0a01018000e60605c040600039814020c818007d60f0301402030698180a01018011a602030144f8c801809180101800086
  | 6, 3, 2 => 0x184741402030018180a0101800b06060440406000398091c05008540060b0a0140203069924830500820006061ac14021b00182cb7050080c0062382804060010980820050080039606008321d001258080c05008dd1b6020323002000e58080c05008925360203004001ca4d97e0c050086a426
  | 6, 3, 3 => 0x20083a06001f58080a0101852646
  | 7, 0, 0 => 0x1014020a8cc92c2506174140203109d240406028041524b810180203040340570b340760a0101800e0405008003904189c080c050080c0020b810760a01018005c7020301402030699ce040605c140203069c080a010185400823810181701018540070202804150312410e25050080c0004039c1838050080c0004381004060001410ce7
  | 7, 0, 1 => 0x90810180a0105492e04060083a0600109c4a04060280406623810940c050080c1a775810180a0101a40e1612830140203069c080c050080c004f3800080a0101800516020310a020300138e0c05008e4060d039c080c05008d8001cb830700a01018001a70203004001c9b40ae040647c14020a801c080c050080c1a8f3811ce0c0500800397
  | 7, 0, 2 => 0x203014020a80072e04060280415248e5c4a0c050080039073812480c050080c007020dc14020300138ed0021c0140215001c080a0133c0c000438124637050080c00768080180a0101800e85050080c0004039c080c0500a4406003810b20a010183408702030b285010d800ebf0203014020a925c080a010180082043aa4180a01018000e7
  | 7, 0, 3 => 0x203014029281834e0c01018540002839c180a0101800e5073894080c050080c1a7061741402030001ce70050080c0004039c000a010646606003010180a6a018001a70002804060d0201cc25020ec140203185c0037050080c00073000080c05008b40061281004060001410ed088830140203001c4a0a01018004204381004060001410ed7
  | 7, 0, 4 => 0x680301402030681ce040616414020d0e5c080a010cc0c000d3810c00a0101800087024a0180a0101800ea902030040600015c080c2c8289e06003810180a010540c6e702031960a0101834e040602804001ca09c080c05008003926b81018023901834057020a0180a010540ce1806164140203001c09270602804060038101926050080c007
  | 7, 0, 5 => 0x20ed0a0a01018c2e00060289e06000398180a010640c001cbcac080c050080c1a74901018520101800e0406028052a000e5c4a0c0500800421cbaa40812050080c007020323a0a0101800e3b060e0140203001c080c050080d290038310a0a01000720e7021c014020a8a800e0406028040600439c00042f02804060032fc180a010640c007
  | 7, 0, 6 => 0x2030ba02030000ae04380080c0002821c080c050080cee0038000802030680a0860617414020300084e9206164140208001c080c0500866001cb9c0180a01000720e7024b4180a0101a58e0006028041a1c8398080a01018000855b8301402361980c0074903014020304034e250203004001c815c140203000920807388c080c050080c1a7
  | 7, 0, 7 => 0x20301402030025ee160602804060d039c080c0513c0c006fb810180a01000732e76803014020310834e000203014060030981859050082a00073810180a010543249702180180a0100072e0002008661d0300192404060083a0600383014020a818340e70b030140203000aae0406028040646069d7e04061480406003810180203001ca057
  | 7, 0, 8 => 0x21c01802000e40ae04060280406004c9c000406008343902b000080a01018c264698810180a0101800ea915830140203001c0802030009205043810180a0100072ab700010184f030000ac04060280406004c1c000c050080c004ab2fc080c010740c0070001018170105400c000c030040600015800040605c041524b030140200124720e7
  | 7, 0, 9 => 0x203014021506872e04060082a060d015cb238050080c000438301402031b8000e76303014020304034e041d828040630839c080a010183408323810040600014100e702180e00a010a800e3b0c030140203069c080c0500800399a388c180a01018200079981014020300010e0437828041503001c080c010740c001cb858080a0101800ce7
  | 7, 0, 10 => 0x20302e020300010e0406028040617869c080c050080c009bbbac080c050087a007024d8180a0101800e0c01054321d03001c080c050080c009ab830140203184340e70b0101802030680ae040602804e903001c1802030000a0e663810e05f050080c007060280406110001ce0049030041000015808591ba140406003858084a050080c007
  | 7, 0, 11 => 0x78180a0101800c0406008003902839c4b3a0602804062139f8085d050080c007024e414020306810e2506028040600171e66040602804001cb8018c0c050080cc560c030140203000c8e9206028041015001c180a010180120073812700c050080c007020300400248e40ae040621414e403001c080a01018010404381018d7050080c1a7
  | 7, 0, 12 => 0x203014027e01834ed00203014021e801c080c0500800399eb81018598f8080c00702030b28501018eee04060080c6e00015c080c05009182a003810500c010180005706164700a0100072e00128801402030018080c0b8080c3600381018300b8080c007050080c0004038f6e0401018004202821c080c050080c1a9e3cec080c050080c007
  | 7, 0, 13 => 0x24b4180a0101834e0406118140203069c2c0c01018200002b8101943050080c1a70202805420300010e04968ec140203185c0941060080c0002b81018020c8740c0070203014020041072e040647c040600271c080c01018c21a02b810180a0101801407020301402034fc00e04064f8140203069c080c01018440002b858180a0101834c57
  | 7, 0, 14 => 0x206014020300010e000b0a014020300181802030000a0e50b894080a010cc0c007020300547030000ae70060e0140203001c080c050080c00a338301402000e41c7b7020300400210e40ae04065141402000e5c000c1c02804060d3011060a010540c007490280406000201cf4402030140203001c080c9c828041a1cb830040600014100e7
  | 7, 0, 15 => 0x50080c001c8201ce00128280406210219a0230602804060038301402000e4ca0e7020ec18170101800e0c050080c0029839c080c050080d4b003810e00a010a80104702031e40a0101800e0406028040600529c080c050080c1a3db8101402370007208775894180a0101884e04050080c1a04525c09480602804060d38300406000680a0e7
  | 7, 1, 0 => 0x5f810180a0101988e0442828043303001d240c050080039073810180a01018354f7020329c0a2781800e0c05008e40600039c080c050080c1a32b800080c053500c1a6020ec180a013f00ce0c1c028040600125c082b0602804060d3810180a01018011e7020301402030029af4c020301402000e5da0c60602804060d38586059050080c007
  | 7, 1, 1 => 0x2060180a0100072e049d030140251801d24041d828040630b812a20c050080c00702030141303000a6e0470830140203069c080a010540049043800080c050082a776065401402030001ce92020080c0002821c08700602804c30039f8080c050080c31702080b20a0101800e0c8f82804001c839c084a060280406003800460c0500800396
  | 7, 1, 2 => 0x202804060027010e1602028042a000e5ce63b0602804060038101402030a80031702030240a0101834e0491828040600021c460c050082a06003812a40a0101800087758301402030001ce040647c140203069c14020a8cc0c0007397c180a01018000e70001014021981834c0c050080c0007171c2c3b0c0280406003810140203068e2087
  | 7, 1, 3 => 0x20280410000e410e3b060080c0002839c080c05008f806003810180a0101800887ab810180a0101800e2e06028040600191e42040602804060d38101802000e4ca057020dc14020300034e04ab030140203069c00250602804421cb010180203000a6057000101859010d800c0406028040600555c0954060280406003810180a0101835537
  | 7, 1, 4 => 0x20301402032e800e920203004001c815c080cae0280406003894180a010540c42702032b60a0100072e4e06028040600039c080c011c80c0002b810760a01018c23970008c760a0101800c0406028055a000e5eb2040602804060038100406000e40a0870203014026180092e8e06028041503001c09580602804060d3afc080c050080c1a7
  | 7, 1, 5 => 0x7583014020300084e3b0c028040600185c0016180080c0002b010180a0106872087024e81402000e410e04060dc1402000e5c085f050080c0032b810140219818004970203014020d1c472e04060f8140203001c084a0605c0406003858180a010191800702030b35e0101800e0406084b20a03001c080c0513d3006003812ba0c050080c007
  | 7, 1, 6 => 0x2030600a0106872e0c050082a1903069c0004100080c0002b011640c050080c00702030144f0300034e0410028040600121c193e1c0280406003d7c080c050080c1a74903014020800188e0405008660600039c08020a8cc0c0002b810be0c01018000570c03014020300034e0c05008d80600039c09230602804001cb8101802030000a5c7
  | 7, 1, 7 => 0x60280415031241ce4e06028040600109c08702c828042a003c84180a0101820007758308c0a0101800e250211c140203001c4a040605c0406003810180a010544400702030140203002c0e0438028040615069d240c050082000043810180a011c8005370616414020a86400e80020301402000e5c080c6521404060039e2740c050080c007
  | 7, 1, 8 => 0x2030046c030000ae040602804060d189c080a010cc0c002139811c0c050080c007001c01402150001cc0406028056203001da0040602804a3003810180a01018360074903014020800034e04b0828040600021c092338028042a0039f8080c050080c1a7020ec14020306810e4e02030040600015cfc041d828040630b810400a0101854007
  | 7, 1, 9 => 0x2028040600020c8e04060082a1d03069c0859050080c0033ba48080c050086a007024f814021981800e0c2c82804060d039c080c0500832060d38108e85050080c0070202804061a80010e04062142e0203001c2c0c6b8280406003810180203001540570203014130a81800e049d03014022d001c180a010180082073810be0a0100072087
  | 7, 1, 10 => 0x21650a020300010e0406028040600591c180a010cc0c00073b401402030001149700011cc0a01019cac04380302e0203001c2c04050080c1a72b938080a010007208702030140203002c6e04060082a0624815c083b06028041a1cb8941802030000a0e702032bc0a0101834e00020302e020306998c0c050080c10003810180a0105420497
  | 7, 1, 11 => 0x20301402030bc00e0430030140211001c080a01018012c0438000870010a800056020301402b381834e0451030140203001c093a06028041524b800080a01018007d60b010180a0128c00e160602804fc03001d7e040602804350038101402030001041702030140203002cced00202804001c821c080a01018340867381014020300011657
  | 7, 1, 12 => 0x6b010180a0101800e049c828040600021c085f050080c00313810180a01068726d702030140203002d8e0405008003955021ed6040602804001cb980180a01018000e7398310a0a0101800e04060280435000e5d243b060280410003830d60a010540c00702030140203002d4e04065a41402000e5c080c0500ad006003810de59050080c007
  | 7, 1, 13 => 0x20301402b701800e040602804fc03125c080c0b8080c0007381014020a800720870602804060003956e04430301402000e5c4a0c01018004202b810180a010540d047025b4180a0100072e9227030140203001c2c30050080c0018b81014020330c00087020301402000e4c8e040602804152494dc000406029c806003030700a0101800397
  | 7, 1, 14 => 0x4901014021981800e04060280400960e5c2c0405008003904381014020300062087128106e0a0101800e0c1c0280406001ddc080c53828040600381014020306810ed7020300433030000ae16060280406001edce00c01018000507383014020a81800b07020301402000e482e0438030220203001c000c01018340507301018594280800397
  | 7, 1, 15 => 0x6028041903000a6ebf02028043303001c080c0500986001cb8101970050080c007021646e0a0100072e040602804a80d0e5da00448828040600381019390500800397021801802030000ae04050080c0004331c180a01018541a07381042591b8280c00702030140203002deef411830140203001c4a04050080c1a043ce8180a010640c007
  | 7, 2, 0 => 0x203014020300160e04060083a0608001c080c0500800311cbccc180a01018000e70221414020306810e2502030144f03001c080cb902804060d38101802030000aab70202804330300072e04a4030140203001c1802030009205073812480c05008003970001014020a92410ca902030140203069c080c9f0280436003810180a0101801717
  | 7, 2, 1 => 0x21c014020306810e04060280406005d5c080c050082a6e1cb810c00c050080d047020301402000e598e2e1d830140203001c084a050080c2a00385a420c050080c00768318180a0101800ed00203014020a925c00041b82804060d30584a0a010185400702030140203002e8e04065cc140203001c080a01019dc00043894080c0500834397
  | 7, 2, 2 => 0x20301402000e692e000500832060002182c30050080c000d3830140203002080e70c0310a0a0101800e04bb830140203001c080a010180071043810400a0101800087020301402035d800e0c050080c1a07105c080c050083e0600382804150c8cc0c007020300406150680ae04050080c0062021c180a01018013d073810185d050080c1a7
  | 7, 2, 3 => 0x10180a2781834d2102030140203001c080cbc82804060038106e0a010180049700060180a0101834c1e0602804060014dd520c050080c10003810180a0101801537064e41402030681ce001d86014020318582c041d82804001cb8101402030001130702030041d03000a6e040621414020d0e5c080c050080c00bc381018850513c0c007
  | 7, 2, 4 => 0x202804060d0201ce9206214140208001c180a0101800a1663cb4e60c050080c007020dc1402030001ce040605d6a0203001c080c0500800c41cb810e00c05008343970b010180a0105492e0406028057a000e5c080c6ba140406003afc080c050080c0070202804061b00010e04050080c0004155c080a01018921a0439c0300c050080c007
  | 7, 2, 5 => 0x248180a0104034c049c080140203001c080c2c82804150d38100415198740c007020300406004100af11020301402000e5c000c0500832001cb010184c05008003970203014020342800e04060280400388e5c460c2c8280406003810140203002f808702080180a0100072e0405008323303001c080c0500af6001cb810180a01018008f7
  | 7, 2, 6 => 0x203014022486872e0c050082a1903125c0004010740c000430000834050080c006020ec14020018472e040602804001ca85c097f050080c00043810180a2781800497af810180a0101800e3b06028040600279efc04060280406003a48e00c0500820007020301402be81800e1806028040600125c180a01018340e663a48080c0b8080c007
  | 7, 2, 7 => 0x202804062106810e041d880140203001c080c050083439073813040c0500800397020dc14020300084e0406028041519925c180a011b800390738101981050080c0070203014e02781800e04060289e0600039c080cc00280406003c84080c0b8080c00712830b20a0101884e0c010180005071edc080c050086c001cb810180a0100072557
  | 7, 2, 8 => 0x20301402000e66ae0406028040637069d240c05008200024b9f8080c050080c007023981402030a834e043817c1402000e5c080c0b8080c001cb833080a01018000e7020a0180a0101834e040602804060060dc080c0b8080c0047b810180a01002f839702030140203000a2e045b830140203001c2c0a010185400073a64080c0513c0c007
  | 7, 2, 9 => 0x656c1402030001ce0406028048c00125c080c050080c00c43a48080c088080c00702030140203000c4f8702030140203001c180a015680c00073810180a01018441a7021c014021500034e0406028040600619c080c290082a06003810185905008dc007020ec140203088c2f8502030140203001c086006028041524b8127c37050080c007
  | 7, 2, 10 => 0x602804060d0201ce04060289e0600109c080a01018006d043810180a01018018a70b03014020304034f3a050080c0004039c1837050080c00073830140203068e20e70008c1802030000ac001c0dc1402030018180a010540049073812820c050080c1a702030c6020a81800e92060080c0002839c0004060083a001cb010180a0101801897
  | 7, 2, 11 => 0x20301402c581800f3302244140203001c180a01018340e50b800080c0b8080c006020301402a381834e0c050080c004e039c080a0101834c504381018598f8080039706028041903000c2e04060082a1d03125e460c050080c00073810180237000720570203014022106872e0c05008323303001c080c050080c004ab810300c0101800057
  | 7, 2, 12 => 0x2178180a0101800e0438030140217801c1802030007205073cb4300c050080c0070205c14020300010e04c7030140203001cc00c05008320600381018ca0500800397020301402c681800e001283004062101582c04060083a0600381018590500a8e007020327c0a01018eee16020080c2a00015c080c050080d8c003878180a010540c007
  | 7, 2, 13 => 0x203014020d31472e92020dc140203001c080c010183405043810140203001500870203004060d1c40ae0425028040600021c080c05008923936b81018020a800920579d0301402000e41ce2506028040615109c00760602804060030584a0a010180008702030055a030000ae041d828040608185c080cc782804060d38100406080000a087
  | 7, 2, 14 => 0x20301402031b8dae0c35964140203001c080c05008003967381018170500800397020306002030680ae0430030c60203001c080c010cc3a06003830b238050082a0070f010180a0101800e250602804061a909c180a01018000ec93810180a0152c003970203014020300322e0a01018000807171d2404050080c1a043810180a0100320397
  | 7, 2, 15 => 0x20301402030032ce3b0602804060d039c080c2c828040029b810c00c010740c00702654180a0101800e16128301402000e5c0004060f80406003010180a0106872657022d8180a0101800e0406028040600651c080c050080c1a29b810180a011c80c717ab81014020300010e040600820001c815c080cc9828040600381018020e81800617
  | 7, 3, 0 => 0x2f8301402000e41ce048e030140203001c1859050080c003a3a48080c0500834397680280406000201ce042c82804001c821c2c30428280406003810180a01018019871283014020310882e9202030144f03001c080c0500800a81cb8101402030687208795858600a0101800e04250301402000e5c080c050080c00cbb8106e0a0101800397
  | 7, 3, 1 => 0x20300406001251ee92050080c1000021c080c050080c1a2e3810180a010007355700058600a0101834c0c050080c3500039c080c050080d9a003810180a01018019979581014020300010e041b8280406001ddc080c1c02804060d38104085050080c00795810980a0101800e0459080140203001d5204060280406003810191f0500834397
  | 7, 3, 2 => 0x2030144f0300072e042c828041519801c080c0500b36060038000820050080c1a60b094760a0101800e18060280406000e5c180a010180064073800083b050080c3166301014020306810eeb02030140203069c080a0105466060d3810be0c050080c1a73c030b20a0101800e1668030140203069c080c05008003976b8001402000e4100e6
  | 7, 3, 3 => 0x217c1402000e4cae0a010540c0004039c083b060080c1a02b9101885050080c00702164140203000a2e040632c1402000e5c080c050080c00ce3a48181205008200070202804064600010e040602804061e801c9c0c0500800390738116c0c0b8080c0070b01014020308800e0438080140203001c080c2c8080c00413c8cf00c050080c007
  | 7, 3, 4 => 0x95810180a0100072e042f83004001c815c08e6050080c1a043b40083b050080c6170b0c014020300092e0c050080c0096039c080c050080c01003858140203000100e727010180a0101834ebf49030140208001c180a010199a00073b40140203000840870602804060003882ed00602804001c839d240406028048c003830b28501018000e7
  | 7, 3, 5 => 0x63010180a0106872e591b828040600039f3e04060280406003832720a01018000e7020280406000233cf1112830140203001c08912c82804060038101802030d4000570203014020a81988e92060280410000e5c4a0438028042a0038301402030d400427020301402030033ae23020301402000e5c180a01018000e4f3894400c050080c007
  | 7, 3, 6 => 0x2031fe0a0101800e4e060280400210e5c180a0101820002e3894080c050080d2073f060180a0101800e0406028048c000e5c7618050080c00043810180a0101834aa702030040600014c8e04060280415031c5c00041d82804611cb010180a0100073607060280406618001ce0406028046c03069c00040100072050430ec4018050080c007
  | 7, 3, 7 => 0xb0301402000e41ce0c050080c0018839c083b050082a0630b810180a0101b440070602804060010882e0406684140203001da00c0500800421cbe80080c050080c007020082a060001410e1618028040617801c00042f828040032b138080c0100072057021c0180a0100072e04050080c2200185c180a010540039073812da0c0101800057
  | 7, 3, 8 => 0x217814020300138e046b828040600021c080a010185e000438101859050082a4970b01004060001410e23020ec140203001c08e606028041a1cb810e08505008540070203014020a81834e000202804060012181926050080c00073a00180a0101800397128301402030681ce042f164140203001c080c0500b46060038101802030000a417
  | 7, 3, 9 => 0x221814020300072e000602804152483980817010180049043894180a01018840871d860180a0100072fa502030140203001c080cd20280406003810180a0100092397020301402033d400e0406028041500271c080c0500820c30038101402030019ced700010e00a010a834c9202030140217801c080c0100072aa02baa4080c088080c007
  | 7, 3, 10 => 0x602804150c80092e0c0500800611c839c2c0406008003902b81018020300062057023981402030a800e04060280406d4869c080a013f00c00043810180a0101801a870b0ec1402030001ce0c4282804060d039c080a010cc0c1000381018020a80072057021a4180a0101800fa702030140203001c09a6060280406003b181830050080c1a7
  | 7, 3, 11 => 0x2028041503000fae0496828040600021c0846050080c000438101802030000acc7060280406003101ce0c2c828040600255c080c0500866060d3810180a0101844007380301402030681ce0438028042a00125c080c6b82804001cb830b20a010640c0070203014021780072e049f028040600021c080a010185400313894080c0101834057
  | 7, 3, 12 => 0x203004060001692e04d5830140203001c0004060082a4902b010c00c050080c1a702028043303000a6f1106028040600039d244e0602804001cb810de85050080c007061301402030001ce0438028042a00039c080c0b80800491cb810c03b050080c6170b010be0a0101800e001c0280406000218180a010180071073810180a0101801aa7
  | 7, 3, 13 => 0x203014020306956e0406028041515125c080c01000c23902b810193e0500800397000c0140203000b8c0c050080c3600039c180a01018921a0738ec140203000c20e70b0107602030000ae04050080c00041edc080c05009f8001cb8101402030018a08702033580a0101800e0c050080039072adc0870050080c00673811cc0a0101800647
  | 7, 3, 14 => 0x128ec180a0101884e00680801402030018080c010543a0024b81018020300188057024b4180a0100072e0415828040600021c080cd70280406003810e00c0101834057020308c0a0100072e0c050080c003db31d1c3b060280406003b40180a01018005c7000b8180a0101800c04060289e0600309c080c9c8080c004138135a0c050080c007
  | 7, 3, 15 => 0x300419030000ac0470828040600021c080c050080c00d7b810180a010546a0070217c140203000c2e04060080c0038815c2c0405008d806003800080c428080c7760613014020300084e00128301402030c58080c050080ca3003810400c0101800057021c014021500084e0406029c80600209c000c1c02804001cb430080c050080c007
  | 7, 4, 0 => 0x20301402080d800e0406028040600281c180a0101800422ab810760203000c20570203004060001542e00060083a060003980834050080c0029b8123e0a0101800087060e014020a81800e040602804001c9edc080a010007208a4b810180a01002363970203014020031472e250220c140203001f6004060280406003c44080c0101800057
  | 7, 4, 1 => 0x2030140203124a6e000203004060023d97e04050080c00043b18180a010180041754a48180a0104000e040602805b2000e5c9c0c050080c005538101859428082a00712810180a011b00cf2102028040600021c080c050082a0654383014020c818540070b0c014020300072e04060080c490d015c080c0500b6206003894080c050087a007
  | 7, 4, 2 => 0x2030140237000daea902028040615001c18ca050080c00073811c20c050080039706164700a0101834e04060080c00be015c080c0b8080c1000383014020304000ab70203014020d39472e04060080c1a02839c0820050080c001cb859d60c050080c0076801014021981800f3302030140203069c080c050080c0029b810560c0500800397
  | 7, 4, 3 => 0x20280406001dc10e0406214140236019c0004060080c0049b0589c0c050080c007024e818170101800e04060481402000e5c080c050080c00dab8101885050087a007000301402030013cdb402030140203001c00040500866001cb010180a0101b661a7021646e0a0105400e92020301402000e5c080c050080c1a9eb810180a012b40c007
  | 7, 4, 4 => 0x203014020306b6eec602028040600021cfc16180280406003afc080c0500800397026d8180a0101800e0c1c028040600185c4a2306028040600381014020a8cc0c4970202804000d0e410e0a01054320600021c180a01018006d073810180a01018005c71183014020300110f21020301402000e5c087015828042a003c50080c050080c007
  | 7, 4, 5 => 0x2033720a0101800e4e02030140203001c080c2c82804153bb9f8080a0101800087060280406003381ce0c0b828040600039c080a010180008c1b81014020300010517026e0180a0101800e92021c0140215001c080c010740c2a0038127c6f050080c00702030140203000fae0c050080c1a071edc080c01018841a02b8101859ad8080c007
  | 7, 4, 6 => 0x60280406002a01ce0c050082a19000e5c080c0500b7a060d3b40080c650080c007de010180a0101800e4a06028040600039c460c428280406003810140203000106270203014020316800e04066ec140203001c080c0500800771cb811cc0a010180008739ce8180a0101800e00060280406211058180a01018000ea6b810180a016e800397
  | 7, 4, 7 => 0x20d014020a81800e04060080c1a62815c083b0c028040630b800460c050080c1a6490301402030681ceeb0211c140203001c08700500854001cb964140203000100e70202804190300010e0c050082a060016dc080c05008d80624b81019800500800397020300406001b40aec6020301402000e5d520406028042f003c50080c0b8080c007
  | 7, 4, 8 => 0x2703014020300156e0c05008f80600039c080c010180005673830140203001da0e70c03014020308800e230602804060d801c080c05008dc1a1cb9f8080c0500800397020ec1402000e410e04af028040600021c4a0c4282804062138000817010180008602060180a0101834e045b8301402000e5c08020a8740c00043810760c050080d047
  | 7, 4, 9 => 0xb0941802030000af5d06028040600039c080c050082a490438106e0a0101820007129c0180a0101884e000602804150c9258080c050080039313e1c080c0500800397020307c0203000a6e040602804001ce19c08e60602804001cb8101402036f8000870b0101402030a834e8e38030140203001c092d658280406003810c00a010cc0c007
  | 7, 4, 10 => 0x2030b20a0156800e920203004060d015c080c050080c0026b810195b050080c1a7020301402ad01834e0405008003936821c080c0101800a802b830b20a01000720e70203014020c80072f33060e0140203001c084a060080c0002b81014020304034087680108e0a0101800ed0020302e0203001c180a010183439073831960a01018000e7
  | 7, 4, 11 => 0x21c0140215000c4ec60602804060d039c080c050099e0600381018590500834717024e814020306810e04065781402000e5c460c050080c000738101837050080c1a70001018170100072d2b06028040600039c08a6060280406003810180a010546c0070203004150e80072e041d964140203185d8c0c1802804060038101830050082a497
  | 7, 4, 12 => 0x602804190300010e04a0828040615001c180a0101918000738101817010540c00702030144f0304000e040605c041503125c0870060280422003800760a01018c20e60203014020306938e0406028040695001c080a0100072086738101802030000aed702638180a0100072e00010180005040398080c050080da9003812460c050080c1a7
  | 7, 4, 13 => 0x24e8180a0106872e0430030140203001c180a010640c000d3810180a011b800497730301402030681ce0405008e4060d021c0004060082a1d24b4e8300c050080c0070203014020070072e04060280406006fdc2c040605c0406003858140203040540070203004060d0e40aea90b0c0140203001c080c05008201a1cb810760c05008b4007
  | 7, 4, 14 => 0x203014020300156e041d83014020a925c4a0a010180008a4b8101402000e410ed7024e818d70101800e040602805c103069d8c04060080c1a02b81018be0500800397020301402370e4dae00060080039028399240c01018200002b88c080c010180005795810180a0128c00e041c0dc140203001d5204050080c000438101817898080c007
  | 7, 4, 15 => 0x3004190e81800c040602804720d0e5c0820050080c01003810680c050080c0070b01018110101800e04060280406e1001c080c050080c009a3830d685050080c00706028042a000e41ce0c010540c0002839d2404418280406003a4a740c0500820007000107602031840ac0c050080c8c00109c080c05008343929b894080a0100072087
  | 7, 5, 0 => 0x10180a011c8e2c04060c0041d03001da004050080c1a043800080c05008dc6d63b010180a0101800ebf0220c140203001c180a010185e00073aa4080c0500800397023981802030680aea206028040600039c080c050080c1ae2b810183e010540c007020301402e201800e04060083a0600021c2c0c010180005073f0c080c050080c007
  | 7, 5, 1 => 0x203014020300394e040605c14020a801c080c0b828041524b8000837050080039602724180a0101800e040602804061a869c7618060080c0002b8301402e4018000e70605c0406001241ce000c0280406000218760c0500832060038138e0c050080c0070217c180a0106872e0406718140203069c080c010740c000d38110a0a0100072087
  | 7, 5, 2 => 0x20dc14020a81800e0406734140203001c9c0406028041a1cb8307037050080c007025b4180a0101834fcc02030140203001e56e1060280406003aa4087005008540070203014020372c00e040602804060d191c080c010a8003902b810180a01001ca39702030ba0a0100072e043802804001c821c083b050080c61323800080a0106872086
  | 7, 5, 3 => 0x216414020a80010e040602804060d105da00406028041a1cbc8c1838050080c00702030b2850101834e04060080c2f00015c080c050080db30038ec180a0101800c070202804150306810e9211830140203001c2c041d828040618bb40080c0513c0c007060080c00308141ce0406028040600739c084a06028041524b8327c0a01018000e7
  | 7, 5, 4 => 0x7a010180a0101800e000c0301402000e5ba0040602804060d3810760c318080c007020301402030022ef9f020301402000e5c080c050080c00e7b858080a01018340870b3401402030a800e0a01018000807331e5a0c050080c00073810180a010009253702028040615000b8e0c1c028040600271cf070060280406003801240a0104000086
  | 7, 5, 5 => 0x2030144f0a81800e0406009f80600015c460c050080c001cb8101402000e4100e70c03014020a81800e0406028040661869c080c42828045a003810760c010740c00712810180a0105492e042c8dc140203069c080c050080c00dbb800080c050087a0060203014020d0e554e040500800491c821c180a01018000eb8b800080c0513c00396
  | 7, 5, 6 => 0x60280406001941ce160203014020d0e5c08590500866060038301402000e41ccc7bf08c180a0101800e04067441402000e5c080a01054660024b812460c05009860075f894180a0101884e04050080c6e00021c080c050092806003810180a01054343970602804060003960e00060280406002218080a010180008d43810180a010540c777
  | 7, 5, 7 => 0x260818590101800e16050080c1000021d240c050082a100038101885050082a4970202804060002354e0c9f1ac140203001e980406028040600381019a405008003970250414020300010e040674c140203069c4a0c050080c421cb8101859010186c007020323e0a011b800e0c050080c1a72839c080c050080c00e9381014020308800087
  | 7, 5, 8 => 0x20a0180a0100072e00400301402000e581838050080c2a0038101402a381800087020301402034a434e0c09028040600039c080c0101800053db810180a0101801d47020280400210e410e0401018000504525c080c050080c1a873810760c050080d2c7020300406003140ae0c8f828040600039c000a010cc0c0007301014020300240087
  | 7, 5, 9 => 0x2504180a0100072e04060080c1a72815c080c05008c21a1cb810180203000ca057020ac1802030000ae0406610140203001c080c0500844001cb81019d5050080c0070b010760a0101834e1612974140203001d7e0c050080c00073828040600068100e70203014023700072e043803014020a925e420c050080c00073810180a0101835497
  | 7, 5, 10 => 0x24e8400a0101800e04d58301402000e5c083b06028040618b810180a01002403970602804001c8201ce040675c140203069c1885050083206003858180a01040003970602804060800062e00022181402000e582c042f82804001cb830140203428000e71281018520101800fd602030140203001cfc25060280406213980300c050080c007
  | 7, 5, 11 => 0x616470850101800e04061641402001c5c2c04050080c00323c44080c050080c1a702033b20a0101800e00060280419030698080c2602804060d3a48180a0104000617020302402030000ae0c050080c003b839c180a01000720e50b810180a0151c0039702030140203068e2e04ec030140203001c08200602804060d380008021981800056
  | 7, 5, 12 => 0x2030140203068aae04050080c0029821c09411d8280406003ccc0837050080c0070203014020306942ebf02030040600015ce00a0101854000738100406000680a0871281018020e81800f2102030040600015d8c0c050080c00073810180a01054920e702032a40a0101800e7006028041903001c180a010003439073800080a010a800626
  | 7, 5, 13 => 0x202804720300010e0406770140203001d240c050080c003db8101802000e40a0870b0c0140203000b8e92060280410002adc09820602804060d3810be0a01000c23970276c180a0101800e591c0dc140203001cfc0c050080c000738ec140203000100e70602804060003bb4e0406028041517801c2c3b050080c10003810180a010186c1a7
  | 7, 5, 14 => 0x60082a19030000ae04050080c0030991c0838050080c00043810e00c318080c00702030b2170101800e00020301413030018180a01018200062381014020a818008470247c1402000e410e0406028042703001c180a0101800620738125a0c05008b4007490101402000e410e0c05008320600125c760a01018000e50bb98180a01018000e7
  | 7, 5, 15 => 0x8883014020304000e0002030041d030698087001018540002b813ba0c050080c007270301402000e554eeb02028040600021c085f050080c000438301402030001c9570b34014020300010e16128301402030c5c087005008202a003b18080c010180005702028040600020b8e1668130140203001c080c01000343902b81018300100072057
  | 7, 6, 0 => 0x20ec04060001410e7606164140203001c080cef82804001cb858180a010186a0071d8301402000e41ce00020301402518018080a0101800083eb800181701018000e60221c180a0101800e04064f814020a925c0870060083a0600383004150e818000e70203014020300090e0406028040600649c080c05008003929b810180a0101801de7
  | 7, 6, 1 => 0x2033c20a0101800f3349030140208001cec0c050080c004e3810180a01018dc537023981802030000ae0406584140203001c9c04050080c00043810180a0101801e07020301402030038ae041d830140203069c080c050080c6a003810180a011c800397050080c00043381ce046e030140203001c5c040602804060039f8080c0101800057
  | 7, 6, 2 => 0x20338c0a0101800fe402030140203001c080c010740c0024b8301402000e4da0e7020301402000e4b8fbc02028040600021c080cf18280406003800080c050082aa8612810180a0101862e000b0c01402000e5809e206028040600381018ca050080c1a70203014020306a80e04060e01402000e5c080c0101800053138589c0c0500800397
  | 7, 6, 3 => 0x20301402030d400e00060280410002ad800041002804001cb000080c050089253649011220a0101800f3302030140246001c080c0500bca06003bac080c05008003970202804151980072e042f8301402000e5c080c010640c0002b858180a010180041700138180a0100154c16680301402000e5da00c050080c0018b810180a0101828007
  | 7, 6, 4 => 0xa01018000876839c0820050082a06003811c60c050080c0070003014020300160c0406028040600191c083b06008003902b810180a010a86c0076803014020300198e1618028041503001c080a0101800aa04381018020e818000e7b5810180a0101800e0c9f028041903001e740c050080c1a07381018020a81800937
  | 8, 0, 0 => 0x49010180a0101800c480b340080c050080c00800010180a01019860070203014020300034c5800010b237050080c007000101939050080c00768010180a010540c00800010180a0100072aa700010180a01018012c700058080a010180008700010180a010180041700340080c0500800397000101859428080c007020ec180a01018000e80001014020a8180008700138080c0500800397
  | 8, 0, 1 => 0x68010180a0101800618024b4760c050080c00849010180a01018001a80b010180a010540c00800010180a0101800cc712810e00c050080c00802128180a010180049800094080c050080c1a749010180a010180008800058080c050080039700010180a0101800317020310acb050080c008020ec180a010180042800010180a0105400397020302e0a0101800498128101885050080c008
  | 8, 0, 2 => 0x10180a010180071700010400c050080c0070203014020a818006180203014020a8cc0c00800010180a0101800c4700010e00c050080c1a7020301402030003439802030600a010180039800010180a01000c2397021c01885050080c00812810180a0101800498024e8180a01018013d800058083b050080c007000101885050080c1a7020301402030007208800000080c050082a496
  | 8, 0, 3 => 0x20ec180a010180039899b40080c050080c008021c0180a01018000e800010180a01018340e700013040c050080c007021c0180a010180049800010180a010186c00700010180a010180055700010180a01018921a7020310a0a01018000e800010760a010180061749010760c050080c00802180180a010540c008020310a0a010180049800444080c050080c00700000180a010640c006
  | 8, 0, 4 => 0x10180a0101834c5749094080c050080c00800010180a01018006d7004e8180a01018000e70248e740c050080c0083f010760c050080c0080001018ca050080c007024b41885050080c008020310a46050080c008021c0180a010180042800010180a01018841a7020327c85050080c00802030140203000726d802030b20a010182000802030140203000920e8020310a0a0101800428
  | 8, 0, 5 => 0x20310a0a010180039849010e00c050080c00800248080c050080c1a700010b20a0101800087020301402030405400800010180a0101800a8700010940c050080c007000584a0c050080c007021c0560c050080c008490101885050080c00812810180a010180039802030b238050080c008000101802030400005700010180a0101800ce7000101817050080c0075f894080c050080c008
  | 8, 0, 6 => 0x318080c050080c1a700000180a01000720e600248180a010182000702030b20a010540c0080008c080c050080c00790810180a0101800498004ac080c050080c00700340180a01018000e70001018590500800397021c0180a010180039849010180a010180049800010180a01018343973f094080c050080c0080203014020300034e5800010180a0101800ed700000140203000100e6
  | 8, 0, 7 => 0xec300c050080c00700000080c010007205668010180a0101854008021c0180a010180062800011cc0c050080c1a7024e8180a010198600800058180a01018000e702030140203000720e800340180a01018004270003014020a818000e700010180a01019180070203014020300092398024e8180a01018012c800000083b050080c6160b0101859050080c008000000802030000a086
  | 8, 0, 8 => 0x12810185d050080c00800010180203000c205702030140203040001a800010193e050080c00700010180a013f00c007020301402030400008800010181701018004970203014020a818540080001018d7050080c00700010180a010185e00700030140203000c20e700058080c0101800057020301402030008439800010180a010a8003970001018020a8180005702030b20a0101800618
  | 8, 0, 9 => 0xb010180a0101800318020ec180a010182000800010180a0101834e57020323e0a010180039800010180a01018007b749010180a0101800398000101402030001149754810e00c050080c008024e8180a01018001a85fa48080c050080c008998101859050080c008000001838050080c0060203014020300072658020ec180a0101844008000125a0c050080c007490101812050080c008
  | 8, 0, 10 => 0x203014020a8180008800010180a010003439700010183005008003970003014020a8640c00700010180a010180077700010180a010007208768010180a010180055868010180a01018001a868010180a010180008868010184c050080c008002fc080c050080c007000101402030003408700484080c050080c007024e8760c050080c00800010191f050080c00700000080a010cc0c006
  | 8, 0, 11 => 0x1018020a8740c00712812740c050080c00800030b20a01018000e768010760c050080c00802030b20a01018009c800010180a01018006270248c1859050080c00800011cc0c050080c0070b010180a01018001a802030b237050080c008001f8080c050080c00700010760a01018000870203014020a818001a802030600a010540c00800010e00a010185400700318080c050080c007
  | 8, 0, 12 => 0x2030b20a010185400875894080c050080c008024e8e00c050080c00800012740c050080c1a70b010760c050080c00800010180a01000726d7021c0180a010182000800010180a01018201a795812740c050080c008020ec180a010540c00854a48080c050080c0080001014020300010ce7020310a0a010182000800010760c050080039700010195e050080c00700000080c0b8080c006
  | 8, 0, 13 => 0x80a0101834086000000837050080c00600094080c0500800397000110a0a0101800087024e8180a01018000e802180760c050080c008002a4080c050080c007758101885050080c00868094080c050080c00800010180a011c80c1a7024e8180a0101800498000301402030a8000e700094080a010180008702030140203040004980001014020300010ed7000001802030000a0e6
  | 8, 0, 14 => 0x10e00c0500800397020310a0a010540c00800000080c0500834396000101402030009208700000080c0513c0c00600000300c050080c00668010e00c050080c008000101885050080039700340080c050080c1a7024e8180a010180042868010180a01019180080b094080c050080c00812810180a010540c008000101802030a80005700010e00a010180008795b40080c050080c008
  | 8, 0, 15 => 0x10180a01000923970b010e00c050080c00800058080c050080c1a7000301402030001ccc7020310a0a010180082812810180a010180061800001240c0500820006000101859050082a007021c0180a010540c008020301402031b80039800010180a010540c1a768010180a01018004980b0101885050080c00800010140203000100e7024b6740c050080c00895858080c050080c008
  | 8, 1, 0 => 0x20306059050080c008020301402030400039800012820c050080c00700010180a01018c21a700010180a010184400702030b20a010180008849012740c050080c0080203014020a818000e80b010180a010180049800010180a01018dc007024e9c20c050080c008020310a0a010180061800010500c050080c0070203014020a81800498000101402030008408700010180a01000720e7
  | 8, 1, 1 => 0x101802030000a08702030140203000c20e8020327c0a010540c0080203014020a8180042800030140203000340e7020ec300c050080c008024e8180a0101800398000301402030001ca1700010180a0151c0c0070b010180a010185e00800010180a010008439702180e00c050080c00800010180a010180120700030140203000100e700058180a010182000702030b20a01018001a8
  | 8, 1, 2 => 0x2c30050080c00627010180a010180039800010191f050080039700248080c050080039700010180a011c80c0070001014020300072087020301402030a8001a8000ec180a01018000e700010180a010007265700010180a010180053768248080c050080c0080217c180a010180039800010180203000340570001018300101800057020ec1859050080c00800248080a0101800087
  | 8, 1, 3 => 0xb010180a01018003980203014020a8180039800138080c050080c0075f810180a010540c00800010760c01018000570203014020300072aa80b248080c050080c008000000820050080c006003ac080c050080c0070001014020a8cc0c00700010be0c050080c00700059a00c050080c00749010180a010540c00800010180a01018005c7021c0180a010180104868010180a0101800398
  | 8, 1, 4 => 0x94180a0101800427000310a0a01018000e7021c01859050080c0080203014020a8640c008000101859050080c1a700010180a01018008273f058080c050080c00802030140203000c239849010180a0101800ab8000000870050085400600010180a010540c49700094180a01018000e7020ec180a010180064849010180a0101800618128101859050080c00800010180a011b00c007
  | 8, 1, 5 => 0x80c010183405600010180a0101800ab702030600a01018001a812810180a010186a00800030140203000920e702030b20a01018000e800010c00c050080c007020301402030003408899a48080c050080c00802030b20a0101800498020301402030003471812810180a0101854008001c0180a01018000e700000180a01018340e600094080c01018000570248ce00c050080c008
  | 8, 1, 6 => 0x10180a0101801047020301402030a8000e800010180a01018013d700030b238050080c007020301402030a800498020ec180a01018001a8000101802030000a0e754858080c050080c008004cc080c050080c007020327c59050080c008000101802030009205702030b20a010180042800010180a01018541a712810180a010180041800010e00c0101800057020310a0a0101854008
  | 8, 1, 7 => 0x30140203000720e7000004a0c050080c42600058080a010185400768010180a010180120812810180a01018001a800010180a011b80039702030b20a010180039812810180a010180008800000460c050080c00600248180a01018000e7490101859050080c008020301402030a800428024e8180a0101820008000301402030001c7b70001018020300084057000101939050080c1a7
  | 8, 1, 8 => 0x10180a01018009c749010180a010185400800012460c050080c007020310a0a010186c008020310a0a01018001a8020306085050080c00800010180a010183408700012740a010180008700010180a010183471700010180a010540049700248080c010180005700010195b050080c00700010180a015680c007020310a0a0101800088000101402030400008702030b20a0101800778
  | 8, 1, 9 => 0x203014020a8180053802030140203000340e80b012740c050080c008020ec1885050080c008024e8180a010540c00802030600a010180049802030140203000100e8020301402030a80039800012740c05008003970203014020a81820008020301402030009208812810760c050080c0080001018020300072057021c0180a01018001a800010180a0104000397000101830050080c1a7
  | 8, 1, 10 => 0xb010180a01018005c800012da0c050080c007020ec180a010180049800010180a010180064700000080a010007208600010180a010186a00700010be0c05008003970203014020304000618020301402030008408800340080a0101800087021c0760c050080c00800010760c050080c1a775b40080c050080c008
  | 9, 0, 0 => 0x1014020300010c049d030140203001c080c050080c10003810180a010180039749010180a0101800e0406028040600109c080c050080c00073810180a0101800497021c0180a0101800e00020301402030698080c428280406003894080c050080c007020ec180a0101800e0406028040600069c080c180280406003810180a0101800087
  | 9, 0, 1 => 0x10180a0101854007000101802030000ac00060280406000398080c2c8280406003810180a01018006170b010180a0101800e0406028041503001c00040602804001cb340080c050080c007
  | 10, 0, 0 => 0x80c050080c006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc888044194f3a8eeecd7737c6e0dc0bd85d6003fffffff84404208f23f427a297f40cd34f1678594f3a8caacd772680c579337a99ef3bf
  | 0, 1 => 0x82248112702e0000007bbfbdf7a8eeecacccc199ffc8887ffe2904579337d2214e48f23f427a29ffc0ff7ddb7eed8fd10037778001d6fb
  | 0, 2 => 0xf2bf66fb3bffeefffffffffe6b0cffffffffffffffa8caac8552702ecd34f1678594f3ffc88857722804f23f427a297f40a8eeec84404008
  | 0, 3 => 0xffffffffffffffffffff84404208f23f427a29ffc0f23f427a297f40a8eeec8552600ca86cc856610c40ffffff84404208ffdbbf84404208
  | 0, 4 => 0xfffffffffe6b0cf2bf66fb3bffeeffffffaddef3bfffdbbffffe6b0cffffffadde630ca8caacd772782efffcf97fffbdf7ffdbbffffe6b0c
  | 0, 5 => 0xa8eeecd772680cffffff84414648f23d427a298fc0a8d99b5772aa95ffeeec84404008a8c8885772280457a440299f2544ffdbbfaddef3bf
  | 0, 6 => 0xfac8887f7a2904a0ae64d3337c6ea8eeec8552702effc8887ffe2904ffc8887ffe2904ffdbbffffefbbf579337a99e630cffc88804400000
  | 0, 7 => 0xffdbbffffe6b0cf23f427a29ffc0a8eeecd7737c6ef2bf66fb3bffeeffdbbffffefbbfffffffadde630c571113288c8391faffee84404208
  | 0, 8 => 0xffc8887ffe2904f7bf7780004208ffffffff7a6b0cfffffffffe6b0cffdbbffffe6b0c5793378000420800000052210c40ffffffaddf674c
  | 0, 9 => 0xedfcf977f7bcf7ffffffacccc399571113288c0300ffc8887e682900f23d427a298fc0ffcaacfffe792e0082248112702e002440000194f3
  | 0, 10 => 0xfaffeead5a630ca8eeecd7737c7f00000001960037571113288c839100000000000000f23f427a29ffc00037668001d6eaf7bf737bbffff7
  | 0, 11 => 0xffd99b7ffeab95ffc8997ffe2915ffc8882dde2104000000000194f30000007bbfbdf7a8eeecd7737c6efaffeeff7bffee5780007bbfbdf7
  | 0, 12 => 0x537778085d6fbffdbbf84404208570000288c010000244000010440f23f427a29ffc000111300008291578000299e2104ffffffffffffff
  | 0, 13 => 0xffc8887ffe2904579337a99ef3bf571113288c8391ffdbbffffefbbfffffff84404208a0ae64d2217c48ffeeecffff7d6effc8887ffe2904
  | 0, 14 => 0x529326a91af3aeffffff84c44219ffdbbffe686b080500117bbfbdf7ffffff84404208a8eeecd7737c6ea86cc856610c40ffeeecffff7d6e
  | 0, 15 => 0xffdbbfadde630cfffffffffefbbf0037778001d6fba8eeecfffffdff00000053333c660dc0bd85d6002ea8eeecd7737c6effffee84404208
  | 1, 0 => 0xffffca57737e44ffd99b7ffe2b04f7bf77fbbfffff0037778001d6fbffc8887ffe2904084088044000000000007bbfbde6ffffffaccc4308
  | 1, 1 => 0xd409904c40011ffffff84404208cd34f1678594f3a8eeecd6617c48ffffee844042080dc0bd85d6003fffffff8440420800000052219cf3
  | 1, 2 => 0xcdb6f5e785d4fbffcaacfffe690c0000007b3bbde6ffffffffffffff0dc0bd85d6003fffffffd7737e6effc8887f7a2904ffffff8441d6fb
  | 1, 3 => 0xffffff844042080000007bbeb9b7a8eeecd7737c4c05001100840011ff7cf97fedbdf30dc0bd85d6003ffffffff7f7feffedfcf904400000
  | 1, 4 => 0xfaffeeff7a6b0cffeeecfe697d48cd34f1678594f3cd34f1678594f3a8eeecd7737c4cffc8887ffeb9b70000007bbe290400244052210c40
  | 1, 5 => 0x7bbfbdf7a8eeecd7737c6effdbbfd7726a0cfadbaeff7a6b0c000000288c819157111300000200ffffffffff7f6eff7ddb7eed8fd1
  | 1, 6 => 0xffd99b2ccc8391ffffeeffffffeef288007b3a2904fffffffeec6b080000007bbfbdf7ffffffffff7f6eedfcf977f7bcf70000007bbfbdf7
  | 1, 7 => 0xffffffffffffffffc8882ccc010057b7778001d6fb571113288c8380f23f427a29ffc0a0ae4053337c44128306881a630cf23f427a29ffd1
  | 1, 8 => 0xffc8887ffe2904ffffffd6614e48a86cc8044000005793378112722ea8eec857737c4412030688084308ffbcf17fbfbdf70024407bbfbdf7
  | 1, 9 => 0xa8ffffd773feff0026648001546a579337fbbefbbf000000299eb1b7f788007bbe2904faffca7f7bffc4ffc8887ffe29155737778001d6fb
  | 1, 10 => 0xfaffeefe69ffc8ffffffd7737e4c0026648001d4fbed7cf977e59cf3ffffff84404219a8eeecd7737c6eedfefdf7f7fcfffffffffe69ffc8
  | 1, 11 => 0x4590312196b0b75700007bbfbdf7f23f427b3bffe6ffcaac8552702ecd74f967c594f3571113288c8391a8eeecd7737c4c0037778001d6fb
  | 1, 12 => 0xffd99b04400200ffecc87fff2d44a8488856600800cd74f967c594f3ffdbbffe68fb88faffeeff7bffeeffffca04404200ffffffffffffff
  | 1, 13 => 0x571113288c839157b777a99ff7ff0013378000d2bba8c8887ffe2904ffffffffffffff0037778001d6fbffeeecadde610ca8ffff84404208
  | 1, 14 => 0x571113288c83b3ffd99b7ffe2b04a8eec856617c40ffffffffff7f6e0000005333bcf7f7ae64fbbf7d6ef23f427a29ffc0ffc8887ffe2904
  | 1, 15 => 0xf7bf77d3337e6e0037778001d6eaa8eeecd7737c6effffffaddef3bfffffffadde630cffc8887f7a2904ffffff84414648ffffffa5d6f2bf
  | 2, 0 => 0xcd34f1678594f3f23f427a29ffc00037778001d6fb578224a99e712ecd34f1678594f3ffffff84404208571113288c8391f23f66fa29ffea
  | 2, 1 => 0x7bbeb9b7a86cc856610c40ffffeeadde630cffffffd7737e6effdbbf84404208579337fbbfffffe5bc7173b7bcf7ffffff84404208
  | 2, 2 => 0x5f519b2ccc8391ffdbbfff7a6b0cffffff84414648ffffffff7bffeef2bf6680004208a8eeecd7737c6effffffd7726a0ced7cf977e59cf3
  | 2, 3 => 0xf73f537aadffd1a86cc856610c40f7bf77fbbe6b0cffeeecffff7d4c571313288cf3910000007bbfbdf7a8eeecd7737c6ef2bf66fa29ffc8
  | 2, 4 => 0xffc8887ffea995f23f427bbffff7a8eeecd7737c6effdbbffffefbbfffffeeffffffeea8eeecd7f77c7fffffff8552722e579337a808f388
  | 2, 5 => 0x8408805d6003757111300000200ffffffffffffff579302299ef384ffffffffffffcc579113299ea395a86ec856617c40ffffca2ddef384
  | 2, 6 => 0x33ffc8887ffe2904571113288c839157111328088380ffffffff7bffee5711137aad8fd1ffffffffffffff0037778001d6c8
  | 2, 7 => 0x579337a99ef3bfffffffffffffff0000358000003ba86cc804400000ffffffffffffffffffca7fffffc4fa7fca7e69ffc0ffffffffffffcc
  | 2, 8 => 0xffffffd7737e6e0000248000002af73f5300004200fffffffffe7b2effc88856600800a8ffffd7737e6effeeecfffe690ca86cc856610c40
  | 2, 9 => 0xa8488856600800fffffb7ffffff70000007bbf3d66fffffffffeeb9d579337a88cc399003553000186d100377780004208ffecc87fff2d44
  | 2, 10 => 0xffffff8441566affecc804400000571113288c8391ffeeecfffe792ea86cc856610c40f23f77fa29fffbffffeeffffffccf23f427bbfffc4
  | 2, 11 => 0xffffffd6614e48f7bf77fa29ffc8ffc8887fff3d66f23f537a29ffd1f7bf427bbfffc4ffeeecffff7d6effffffd7727a2effecc87ffe2904
  | 2, 12 => 0xa8eeec84404008000000288c81910026648000400800000000008091000000288d95f3fffffffe69ffc8f23f66fa29ffea571113288c8391
  | 2, 13 => 0x10440a8eeecd7737c6effeeecd7737c6e00000000840011fffffffeedffd908408804400000f708007aac2900a8eeecd773fcff
  | 2, 14 => 0xffffeeff7bffee579337a99ff7ff573553288d87d100001100000011faffeead5af3aefa7fca044042000000007bbfbdf7fadbaeff7afbae
  | 2, 15 => 0xf23f77fa29ffc8ffffffffffffccffffffff7bffee00822480004008579337a99ef3bf578000299e2104f7bf66fbbfffee00000001120026
  | 3, 0 => 0xffffffacccc399571102288c8380ffffffadde732ef23f427b3bffe60037778001566affffca7e69ffc0f23f427aadffd1f7bf77fbbfffff
  | 3, 1 => 0xfa7fca7e69ffc0ffd99b7ffeab95fffffffffefbbf579337a99ef3bfffffeeffffffee000000000000000500358084003b00244000010440
  | 3, 2 => 0x24400001044000000000000000ffdbbffffe7b2e0840bd8440003bffffffffffffff0000007bbfbdc4571137a88c83bb579337a88cc399
  | 3, 3 => 0xffffffaddef3bf0002248000502a00000052210c40571113299e83b7a8eeecd7737c6e579337a99ef3bf000000000000000000358196003f
  | 3, 4 => 0xffffff84404208fffffffffefbbffffffffffefbbff73f537aadffd1a8eeecd7737c6e579337a99ef3bfffffeeffffffeeffffffaddef38c
  | 3, 5 => 0x11462faffeeff7bffccffdbaefffefbaef7bf77fbbfffccffffdb7fffffd50037778000d2bba8ecc857732c440037778001d6fb
  | 3, 6 => 0xa86cc856600800ffffffffffffff05001101960037ffffffad5af3aea8eeecd6614c48579337a99ef3bfffffffffff7f6effffffffffffee
  | 3, 7 => 0x57b777a99ef3bfa8c88857722804ffffff8440d2bbf23f427a29ffc057933780004208ffffffff7bffeeffeeecadde712e
  | 3, 8 => 0xffdbbffffefb8cfa7fca7e69ffc0a86cc856610c40a8eefdd7737c7fffffff8440423ba8eeecd772782ea8eeecd7737c6e579113299ea395
  | 3, 9 => 0x52210c4000111300008291f23f427a29fff3ffffff8440c299579337a99ef3bf001113000196f3ffdbbfd7727a2ea8eeecffff7d6e
  | 3, 10 => 0xfa48887e682900ffffffff7bffccffffffffffffff001113288c8391fa7fca7e69ffc0571113288d97f3f73f427aadffc0ffffffd6604a08
  | 3, 11 => 0xf73f537a29ffc00000007aad8dd1ffc8887fff2d44f23f427a29ffc0ffffffffffffff00000001123026faffeeff7bffeeffffffffffffff
  | 3, 12 => 0xffffca7fffffc4fffffffffffffffaffeeff7bffeeffc8887ffe2937f7bf77fb3bffee00000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000001ffff000eec07707c6e0fc0ff87fe007fffffff80000000f00e0078007c00cc30f06781807000000007700000038003800e738f
  | 0, 1 => 0xfc71107881f01e0000007fffffff000eec788f8391ffc0007ffe0000038003fff18c70f03f007801ff80038eef877e0fe1003fff8001ffff
  | 0, 2 => 0xf03f007801ff8efffffffffe0000038eef877e7fef0000000000700efc71f07f818070ffc00007700000f03f0078007c00000eec00000000
  | 0, 3 => 0x38eef800e7f8ffffffff8818010000e0000007f80f03f0000007c00000eec00000000fc7ffc7ff18c70038eef80000000ffc00380000000
  | 0, 4 => 0x38eef877e0000000e0000007f8effffff800e738f038003877e0000ffffff800e00000000000770700efc30f07ff18070ffc003fffe0000
  | 0, 5 => 0xeec07700000ffffff80018c70000e0000000f8000311387718391ffceec000000000000000770000003bffc000f8c70ffc003800e738f
  | 0, 6 => 0xf000007f700000000e0000007c0e000eec0000700efff1107fff8010038000077e0000ffc003f80e738f038003800e0000ffc00000000000
  | 0, 7 => 0xffc003f80e0000fc7f107881ff90000eec00007c0efc7f107881ff9effc003fffe738f038eef800e0000fff113f88f8391f03fec00000000
  | 0, 8 => 0xffc000780e0000f3bf0380000000fffffff8000000fffffff80e0000fff113fffe0000038003800000000000007ff18c70ffffff800f8c70
  | 0, 9 => 0xcc30f067f18070fffffff88f8391fff113f88e0000ffc00078000000f03f0078018f80ffc0007ffe700e0000000000700e003ffc0001ffff
  | 0, 10 => 0xf03fec00000000000eec07707c7f00000007fe007ffff113f80f8381fc711078818010f03f0000007f80003fec0001ffeef03f007801ff80
  | 0, 11 => 0xfff113ffff8391ffc013fffe0011ffc000000e00000000000001fffffc71107fffffff000e0007707c0ef03fec7f71ffee0380007fffffff
  | 0, 12 => 0xfffff808fffff03800380000000ffc000788e0000003ffc00018c70f00e0078007f8000311380018391038000000e0000ffceeffffe7fef
  | 0, 13 => 0xf380007f7e0000fff113f88ff39f038003800e0381038003877e738ff3bfef80000000000e0000007c00ffce007ffe7c0effc0007ffe0070
  | 0, 14 => 0x738effffff808e0011ffc003f80000000fc013ffffffffffff0380000000fc7ffc7ff1fc7e000eec07700c60ffceec7ffe7c6e
  | 0, 15 => 0xffc003800e0000fffffffffe738f000eef80007fef000eec077e7fef00000007707c6e0fc0ff87fe006e000eec07707c0effffec00000000
  | 1, 0 => 0xffff0007707c00fff113fffe0000f3bf03f80fff8ffc7ffff881ffffffc000077e00000c40fc07f000700000007fffffeefffffff88e0000
  | 1, 1 => 0xfc0ff87fe0071ffceef80000000cc70f067818070000eec00007c00ffff00000000000fc0ff877e006fcfb0f3800000000000007ff1ffff
  | 1, 2 => 0xcc30f067818070ffc0007ffe00000000007f71ffee038e03877e7f8f0380ef877e006fffffff87707c6effc0007f700000ffffff8001ffff
  | 1, 3 => 0xffffff808000100000007ffe738f000eec00007c000fc013808e0011fc70f07ff180700fc0ef87fe006fffffffe7f18070cc30f000000000
  | 1, 4 => 0xf03fec7f700000ffceec78007c00cc30f067f18070cc30fc67818070000eec07707c00ffc0007ffe738f0000007ffe0000003ffc7ff18c70
  | 1, 5 => 0x7ffe7fef000efc07707c7e03800387700000f000007f700000000000788f8391fff11380000000fffffffffe7c6effffffffff8ff1
  | 1, 6 => 0xfff113f88f8391ffff007fffff8ef0000078000000fffffff88e00000000007f7fffefffceeffffe7c6efc70f07ff18070000000077e7fef
  | 1, 7 => 0xffffff877e7fefffc000788e000003bfff8001fffffff113f88f8380f03f107801ff90000e0000007c00038f0f800e7f8ff03f007801ff91
  | 1, 8 => 0xffc0007fff8010fffffffff18c70fc7ffc000000000380038000700e000e0007707c0033cf0f980e7f8ffc30f07f818070003ffc7fffffff
  | 1, 9 => 0xeef87707fef000eec00007c6e038003fffe738f000000000e738ff38000780e0000f03f007f71ff80ffc0007ffe0011ffffff8001ffff
  | 1, 10 => 0xf03fec7801ff80ffffff87707c00000eec0001fffffc70f07ff18070ffffff80000011000eec07700060cc30f067f18070fffffff801ff80
  | 1, 11 => 0xffc0007ffffffff03f007801ff8effc0000000700ecc30fc67f18070fff113ffff83f1000e0007707c00003fff8001ff8f
  | 1, 12 => 0xfff11380000000fffffc7fff8c70fc40007ff00000cc70fc67f18070ffc003f8007380f03f007801ff8effff0000000000cfb0f3e7fff3ff
  | 1, 13 => 0xfff103f88f8381038eef800e7fef0000038000738f000000077e0000fffffff80fff8f003fef8001ffef038eec000e0000000eef80000000
  | 1, 14 => 0xfff113f88f83ffffc003fffe0000000e0000007c00ffffff877e7c6e0000000771fffff38e00780e7c0ec030006001f380ffc0107ffe0010
  | 1, 15 => 0xf3bf0380007c0e003fff8001ffee000eec07f07c7e038eef800e738ffffffff88e0000ffc00078000000ffffff80000c60ffffff80000000
  | 2, 0 => 0xcc30f07f818070f03f007881ff90003fff80007fef038000000e700ecc31f067818070ffffff80000070fff1fff88f83f1f03f007801ff8e
  | 2, 1 => 0x77e738ffc7ffc78018c00f3bfec000e0000ffffff80007c0efff11380000000038003877e7fefc0300060018000ffffff80018010
  | 2, 2 => 0xfff1ffffff83f1f38003ff700000fffffff8818c70fffffff801ff8ef03f0000000000000e0000007c0effffff87700000cc30f067f18070
  | 2, 3 => 0xffff13f88fff91fc7f007ff18c00f3bf03f80e0000ffceec7ffe7c00038003800e73810000007fffff8f0000e00770706ef03f007801ff80
  | 2, 4 => 0xffc0007fff8391f03f00780fff8ffc4eec7ff07c6efff113fffff39fffffec7fffffee000eec07fe7c7fffffff8000700e03800380007380
  | 2, 5 => 0xc40fc07fe007f03800380000000ffff03ffffff8f038000000e7380ffffffffffff80fff113f88f8391000eec07707c60ffff00000e7380
  | 2, 6 => 0x7fffc0fc7ffe0070fff113800e0381fff113f8018380ffffffff71ffeefff113ffff8ff1ffffffff7fffef003fff8001ff80
  | 2, 7 => 0xfc013808e739ff3bfefff7fffef0000ff8000007f000eec00000000ffffffffffff8fffff007fffff80fc7ffc7ff1fff0ffff03ffffff80
  | 2, 8 => 0x38eef87707c6e0000ec0000006effff1380000000fffffffffe700effc0007ff00000003fff87707c6effceec7ffe0000f03fec7f718c60
  | 2, 9 => 0x7700000fc3ff07ff1fff00000007ffe7c6effffffffff8391fff113f88f8391003fff80018ff1003fff80000000ffceec7ffe0c60
  | 2, 10 => 0xffffff80007c6efffffc00000000f3b103f80f8381ffceec7ffe700efc7ffc07700c60f03f03f801ff8fffffec7fffff80f03f007fffff80
  | 2, 11 => 0xffffff87700c60f3bf03f801ff80ffc0007ffe7c6ef03f13f801ff91f3bf00780fff80038eec077e7c6effffff8770700efffffc7ffe0000
  | 2, 12 => 0xfc7ffc00000000fc7110788f8391000eec0000000000000000018391000000788fffff038eef80007f80f03fec7801ffeeffc003f88e0381
  | 2, 13 => 0x18c70000eec7ff1fc7effceec07707c6e000000008e0011fffffff88fff910000ec07700060ffc000788e0000000eec0771ffff
  | 2, 14 => 0xffffec7f71ffee038003800ffffffffffff88f8ff100001380000011f03fec0000738efc7ffc00000000000000780fff8ff000007f70738e
  | 2, 15 => 0xf03ffff801ff80fffffff80fff80038eef87707fee00000000000000fff113800e738fffc000788e0000f3bf00780fff8e0000000770006e
  | 3, 0 => 0xffffff800e0381fff100788f8380ffffff800e700ef03f007f71ffee003fff80007c6effff007801ff80f03f00788fff91ffff13f88fff9f
  | 3, 1 => 0xfc7ffc7801ff80ffc003fffe0381038eef877e738f0380ff800e73ff038eec077e7fee000000788180100fc0ff808e007f000eec00000c60
  | 3, 2 => 0xfc7ffc78818c700000fc00000070ffc003fffe700e0c40ff87f0007ff3bf03ff7fff8f0000007fffff80fff1fff88f83ff038003800e0381
  | 3, 3 => 0xfffffff88ff39f0000000000700e00000007700c60fff113ffff83ff003ffc0771fc7e03800387fe73ff003110000180100000ff87fe007f
  | 3, 4 => 0xffffff87f00070ffceeffffe738fffffff877e738ff3bf03f80fff810c4efc07f07c7e038003f88ff39ff3bfec7f7fffeeffffff800e7380
  | 3, 5 => 0x7c6ef03fec7f71ff80ffc0007ffe738ef3bf03f80fff80ffff13ffffff91003fff8000738f000eec07700c60003f038001ff8f
  | 3, 6 => 0xfc7ffc7ff00000ffceef877e7fef0fc01387fe007fffffff8000738e000eec07700c60ffc003f88e738f038eef877e7c6effffffffffffee
  | 3, 7 => 0x7f0007003bfff800e738ffc40007ff00000ffffff8000738ff03ffc7801fff0fff11380000000f3bfefff71ffeeffceec000e700e
  | 3, 8 => 0xffc003fffe7380f03fec7f71ffe0fc4eec7ff00c60000eff87707c7fffffff8000007f000eec0770700efc7ffc07707c6e038003800e0381
  | 3, 9 => 0xfc71107ff18c70fc7113f8818391f03f007801ffffffffff8001839103b113800ff39f0031138001ffffffc0038770700e000eec7ffe7c6e
  | 3, 10 => 0xfc40007ff00000ffffffff71ff80f3bfeff80fff8f003113f88f8391fc7f007ff1ff80fff113f88fffffffff00788fff80fffffffff00000
  | 3, 11 => 0xffff13f801ff800000007fff8ff1ffc0007fff8c70f03f007ff1fff0ffffefffffffef0000000000700ef03f007f71ff8effff03f80fff8f
  | 3, 12 => 0x38e00077e7f80fffffffffe7feff03fec7801ff8effc0007ffe007ff3bf03f801ff8e0c401000800010
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 486 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 486 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 486 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 486 then wireAt i else 0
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
  | 5 => 48
  | 6 => 934
  | 7 => 2723
  | 8 => 758
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfae8b193fa210620f9ebae8cf7769b32f2eb2755ed04abbfeaca9c1ee304ca68e0e98a9ddd1a5b1cdc90d3b9d4ab8b88bc92799fb5d9711eabc1d843a3e4adbd9edce94590e98bbf867c16c28614a5d07f3c60477b2f0be479b4e91177cb72c46ec8266b6caad9e060a19a69602c92075f77576d55dfc31b4d0bc2944d03fc7e4cd75e0047c492f23c559242377d550c36915c6e33a378f0331e2f5f32dec133317bbc501ede97f31c630d640cc67e930a4f676a0722acec06f786ca04674300
  | 6, 0 => 0xfb1193a0f66ac310f3815940f261e2c0eccb7400e6880cd0e4eb23d0d90021a0d891f440d587b960d0aaccc0d08f1500cd796ee0caedf080c9485630bf576830be6965e0bd83bfb0baab2fc0b473ba10b418fdd0a40946b0a3b677a09ed174909d61b6709c51f7d09a7e2cd0980e6e50960dc4508eb11d108d7f62e088b9c37085988c5083deb500830c1c007d0354107c34b5d07b18e4b0759c8220755190c06c5979e05fcea2e05fbbb8705ada71c058e732304e6bdd804e437fd041979bc0403712c03f85dbb03d201c103cdafc403b34bc003ac249f02ed76e002ec860702e9859d02911c0a027b432e0238ea670206798801eae11801766d810070b0dc
  | 6, 1 => 0x22253f4c220c1d132195415a216eb1d720f4f3eb20bf6941208ae943208851c32073a3a42039fdd71ff2102c1f6134931ee36c6c1eae38ee1e75518f1e6874261e6218d31dca59811dafaea91d7550671d4a39ee1cf976941cd098531c8279a41c69b91f1bdc203c1bb9f6c01b30be7f1afd64681af254461ae67c281a242cac19fd3d8a19cc7a0b19b9c868197e5ef618e35781185ae160181e362d173fcca6173f0b25170db36c17015c72170095b516e53d6716b8822d1684bc1f167d670d1658ec5615ec3cf415ac2a1515a298ce155c002a14230f881385f3fe128a575d1242351f11ef7e1e10d770d910c1f73d10afd4c410695eca0fcca3cd0fb60652
  | 6, 2 => 0x34702ab833f5467333e5ce0d336f124e3334713132fc7e7c32e78f0d32e6878432124cbd3149981b30e75161308b8d4b30236ef030209e242f387eb52f3697e72ec077e72eaac7592e9707072e55ab862dd6ffb62dd139c52dcfdca22d555d492d4ed0932d22fee32ca7cc942c52e3f22c1735d62bedc5d12b4fd7bb2adfb6b62a37e5e92a3265fc2a0c930729be0e8329814ba02979221b28d8aae128d427a8287043be285367de2829c60a280c8360280c13872761799a271970ac26cfb50a26c2811a263f8ca325fa3fed25cf1dbf253be3bf24df4e5224979b83247056662417a42e2402d8e523f5ee3523d157e9238ec98922fdda5c22b7e7cf2285a59f
  | 6, 3 => 0x44177c78441460eb43cfd02242e4600b42de58b442c4d292429a249b427ba6054237843941e3e4004183cd8d41826078417ae7e74126cadd40ccae4440c35c7e40bf34ea40745b4f40096d3c3fda6fd23fb9c1a73f72537e3f082ffe3ebbd6c93e4f02e13df2511e3d7b1e3a3d6089e83d5352743ccc59643cc117773ca9f1eb3c07c4dd3bd5ac933bcfa0093bcc4b8e3b9c4ab03b9987fe3b8640143b124a5b3aef69c83aaaf6cd3aa4143c3a9af2043a3931883a151ed139ec9a3e39b487b639a6d15b38ce83ba38a41372382b0c47381aa4aa37acd33a379c2fd2379a7acf37563804374712233682ab04367fe06b35ff710d3552552734bd92e334ab5128
  | 6, 4 => 0x55a88e455594f79c555c98fb54dcb72f546f0da554290441541930715416fb6f53c5100b53a6492f53a18100539988965391b86c53569780532cafce5321809252a6ae46519bc5ef50fbe2dd50ab0dde506d52fe501d94f94faab1384f94b3b84f90cd664f5f97b54ec31ab64e875dd94e31d03c4e08c2864ddec60e4d9f88fe4d34f5a44cd58aef4c6b89114bef001a4b0b17e04afa77e04a55eed6493d1978493542c6490416d048e58c7a48d8f3fd486cb58948634aaa4860656447d3629f4789a6fd478064a1475d2eb44716c15246c1b2c846bb607646b7520f4690d053466a84624654f8f046175dfc4593a461456b3530456b1e31453171104503f0ff
  | 6, 5 => 0x67b02d2467ae2a0667734ea967599205675059e16738953966c490a266ad06a5664a7a6265f0242d657e37b6653d59ad65334e936515081764f83f6464865663641e4d8c6412729763045fa462ba0831626a65386238f1e46201fa3e61e54ad361da81d36108626f60d5834a60a1bfe55ff2ebbb5fa915575fa5e51f5f76091d5ee1c97e5ea81ca65e6e45bc5e2da96a5ded4f685d97b4845d6eca4c5d3edab75d03b9ec5cfc81f05cf2a95d5cb15bad5c58948f5bce51b95bb539575b9d0d2a5b5b8b7b5b4b89a85b2db6165a22c19f59e43a0359e186015964393d592a4abf581b843c57ee3515574e865e564852af562a24d6560e102d55e3f0b255c4d39e
  | 6, 6 => 0x7a5d67a27a2752307a2269da79e20780796887ab7968525e78b944807868fef8784c3d1077efbb207758a99a772d50a8770eedf8768dade97599c6ae758f3ea774b1b01a74297a2b73a01967739549a7738c5508736c3eab736aa94c7312237a729c61457259cf00722046f471c71b6c71a8d4f0719a3f5f70dec19470a3e675709b0c51706fd1176f700aa16f3826e16ea8488b6e4d8bd16d8e24226d7798196d50b4c56d257b046ce676406c7eecf46c2577a76c21d2206bb2abdd6b8d4eaf6b85ca486b31f2bd6b07e4386adbdc966aba7bd46a2385926a1cc2606a10d72669c9f49669b7b87869a5669b69904ec96902868068af7b6d684ea6b8680978ab
  | 6, 7 => 0x89cbc50b89530e3f88db829f887756308863e0d78825b57d87f4a24f8765c289875d8dfa86c1e3f2865095eb84fccbd184d9857284d83f7f84d4a6c584689b4d84437937844096a3842712f883ae4b3c83998e338373aa1f833bb76a8326c7fb830830648305193682e425b182ad95638231c222820207a781ea047c81ab944881aacd8b818f753d816a7cf38169c1c08128988f809bfbe68056590480519ef17ff33fb47f77b7a37f472a9d7f3dbb337ef2f71c7eab6caa7e92c19b7e5fcb207e5dc07f7de6cdc47dcaccc77d8e09817d30fc317cc623967cb729807c2cfebf7bf339157bac1da57b3832d67b2cd1b77a98c0657a89920a7a86c7ca7a819ad9
  | 6, 8 => 0x9c86a0589c7ae5fd9c7227e79b88dbb69b35c5219b0d583d9b0342dc9a8d18299a42f02f9a3c86029a28005299ef1dd7995e58c3994239b898ee056d9830ae1497a78488970a04a096e13429965d1dac9645861695ce122595b7d2cb9579562a9577e7ad95710ce99570da5995466c8e94fb322094f62b6094b1cd8f947b3909942b83769427501193bb99a092fd9fb492a960439272be0691db2e5091c3067b90f9298090f3eca990d34e3990840bcd907f0dbc902d5b0c8fa1088c8f346e288eaa2abc8d7742728ce6acb38ccf77228c6bfdd58c6474958c0b847c8bd505418b0086ec8afce0bc8ae36bc98abef05a8a7a9a9d8a44b64989f5a01189ea70d5
  | 6, 9 => 0xae6945c9ae651889adda46ddad73aa6ead40f3b4ad2a22c7acd99b96aca1b679ac420587a98398f3a9313c76a9144644a8cc5a0fa87131bda801fc3aa702c0aca67d4085a6695dc4a65948dca63fc380a61cceb8a5d52d40a4989710a49448e9a46b4488a41cad35a409ce84a3c5c7bea3b9a7fda387c9bca2dee76ea2c7c1e2a2b342f0a27adb1da258cef1a25040d0a24d3e86a213a477a204a732a1ea4d8da1d9e057a1d081b0a1b98864a1745b98a170deb3a14b3eada12a1841a09d03cba0993809a08ea8e4a045cebda02eab3c9fd24cb89f64b6dd9ef044e39eb63d339e9f7e499e3c3eec9e391c8d9e2dbe589dca5ceb9d8eef8d9ce633969caac1ff
  | 6, 10 => 0xbfd81a8bbfbf4b9abf1e13c8be2947dfbe159181bdd81e3ebd7f55ebbd2750a1bd15572dbd119d12bd118863bd0e86c7bc09aeb6bb95a876bb9554cdba5bfb4eba55d3adba170c41ba04a7adb924700fb91a75eeb834c735b7e5d728b7a85ba2b749d50ab71a8f34b6eb0984b6ad8125b6948d3fb640a7e6b5ed3c51b560fd86b55a22c0b5508dedb51f585cb4d962f6b45d867ab4458a1bb3f16d26b3439892b3110d5eb2f6302eb2e8899cb2a00218b26bb8a9b242d147b22e73c4b219bac1b1415347b114bc38b0afe2f7b092519eb0818a54b08070e3b0768713b03febd2b03ee8f2b03177eeafedc94eaf16d433aeec9bcaaeb1faadae961b85ae6d575a
  | 6, 11 => 0xd222218ed1c31977d1b7e16cd18f0343d161a9ead148aa12d143ca68d125c1b8d1256833d000bef7cfe19cc8cfd6e79ecfd29977cf994254cf57e870cf171212cee3930fcee16e81ceda90b0cebcaa6dcde62272cdd36d7eccd65c3ccc621cc6cba431a1cb35d556cad7f953cac600b8cac0d3c7cab7d73dca535851c9e681e5c9b6a5e3c90fa1e4c89d7b8fc89798d3c888a435c7adf1c2c75974f2c6f3f95ec6871d18c62ccc73c5fd5e6bc576664ec525693cc4e6d6e9c4acc54ec48b5772c463bb14c4374b3ac3d48295c3c4a733c3a5fa49c2d474bfc28ba3fdc20f8903c1e027afc19b6e3ac1397415c125c4ecc0aefa8cc021bcacc000839fbff50d66
  | 6, 12 => 0xe59a4bdce55a38fee5218b8fe4db98e8e460b090e458c67ce4268446e3fad28ee323f28de2d4f104e2295a12e1c1513be12b8cdfe1014f7ae0c244d8e0b558c8e09cf687e06c626ee029beaee005bae9e0008df8dfa7788fdf60b63ddeddbc76ded30812de3480bcddffa301dd82b20add7a17a8dd580b4fdce00442dc530cc6db94fc58db495c72db30c8b3db2c04c2daae7260da085788d9f296cfd9beb243d96fb1f8d96a2915d9598d00d932fd7dd9143cc6d89dbbeed83bcf6bd83420ded7d9a38dd7d48127d78489b0d6e154c1d666a11bd5eeb4bdd5ede292d5d7e600d5ace93ed5958d39d513cb52d3d2f872d3b8f2a0d37e4266d34f909bd347ade0
  | 6, 13 => 0xf82b2ae2f82741a8f7fc4f19f79af572f790e489f6e6eebef69881caf685e050f640d3e6f5dedc51f575af72f55cc843f536cb10f52b20adf524d58ef50fe61ff4998b8ef46fda19f409828ef405d141f3ef80fbf3ea2c49f34a8bbaf23f7728f160d5c7f1256667f0d41a31f0508069f006c4c7efdc0a0cef7727a5eeebd5daee6b0543ee588312edb2683aed2150faed026febec4582deec269e66ebf9dd81ebed4b1aebc30be4eb9e1ad9eb984df5eb470726ea6026b5e9d2dd78e9c4d5cfe9adb043e95b28bee941c7bee8f80c1ce8d88633e7a6d6ebe772a3ede7553bb5e7469a8ee7353c59e707d935e66f6ee8e6527f1ce603a49ee5bd2872e5b045d7
  | 6, 14 => 0xfff239c3ffe602bdffb9bac1ff3c06beff2ee50eff256868feff5658fdf9659afdf4a2a0fdd3efbcfd95d71afd3b5006fd060b30fd03f230fd01a696fcf5bcb6fcc34916fc9896b5fc813e75fc516273fc2ca49dfc1e9ecafc165096fbafc72cfba13badfba0428cfb9a71fefb95b7a4faf00008fad3ffe0fa937602fa559ad7f9adb550f9963cc4f914f4cdf85db49af83057d3f82d7c9b
  | 7, 0 => 0x65b88aa0648b01b0630021d0626d8910614be9f0613f48206058e7305ecc2ee05bf0a7e05b8ad5a05b2eac505ab6a7705a82a2b058c8cb80584bedf0573298d056af0ba0567fa51055450540551f2ae0544cdf605406a460532d23704e13ce004ddb5730499b2c104715e16043d33b9041cbc3103f28e3f03e863b503ddb4b703d42f3f03d235f903ad58cf03a7a7ad035871b4034547c70335143e02f5fddb02e42d5302d3625402a36d9d0263fddc022109190220bdc801c3b20001be086c01b3c5c501a5ef43018e690b0183aeef017d5a380179613101766d81015f4010014657c00129179e0118105d01035fe800fb7f9100cb0f8c00a8eff1002f4827
  | 7, 1 => 0xc11c00d0bfacb4f0beb6bb80be71cd10bac83940baab2fc0ba8a9e60ba2b5cf0b66943c0b64c0700b2837460b2284d00b0d46330afaed940a9cd3050a82aa110a61674a0a3643350a2d480b0a01adfb09f7460b09eaef4409d41c9d09ca1cde09c8d28f09bde8e109baeccb09a12a7f09980d660993718c098a34cd0971ca1b09691cef09646595094b711c08f2644d08cb9ce10895d5190892763f088b9c37087d4564086df8bb08359101082b9e3d082470f70812e9d207f8a01807ce1bcb07a0920907983db60750f5920749dc2007493bb1073f35800735b008073325e0070aff0d06e0c14b06c5f4a106afa0d906a947f10694c235068d4b130672c3e8
  | 7, 2 => 0x11b4999e119a205711967b2011664cfb115b2e17115a8b5e1149f222110fc78210f945ef10f31c5810ee966510c9a57610c79138109959ad10873aff106e2b611056c74b10391595101cf3100fe10b760fcc143d0fa21c940f9f8c4e0f7d0cdf0f747f2a0f6a88660f52f7e70f4449ac0f39231c0f27162b0edabba70ed51c0e0e7b5b730e68bc0a0e62c7b30e61175a0e5b61820e5684bd0e4dee2b0e4468b30e41de8b0e2361c90dfa82c30dde4b6f0db8a9780db766cd0daeef0b0d6a41550d0994b80d0593ff0cdeb64a0cd559e60cd020e50cc33b380cbb9b490cac17b70c9328990c76b2fc0c7515ce0c6522a70c4d96010c3025590c2ff16d0c2d1daa
  | 7, 3 => 0x1796a807178e4e9e1783d36c176707ad1747ce40172babbb16c879a316c4ecbb16a0d74d168319a41682538b167ebc1d1674e95d1658ec561635ced616202697161b6076161ad83315e78dfc15e3d4b915c683ec15c5698315b8d2ee159b56a6159b4cde159301331585b98815653d68155d1ba415522f70154ef37815303b881515e26114dd730214c1c479149a4ea1146907d9142e49d6142d93f51419704e14061e1d1405c61e13fda56313eef65413ec0a3313e81e5613b4922613ac2e7a138eec7e1383ce791357233a134ffb8f133bd655131fe96f12dd98a112b621211288b046127d3d8e1269c407123727b51236eff11231c29f1227f09d12235b8f
  | 7, 4 => 0x1c91f0b51c54452b1c3444581c166f5f1c0377111bdc203c1bdb1f341ba9074c1b9b06e31b8240731b77905d1b5aa7ce1b30be7f1b23c71b1b0cee2b1af0de741ad576b71ac1d9641a9a638c1a8dde0a1a812e9f1a7cb64b1a528cec1a3f93451a181d6d1a0fd8341a0397ba19f944a419ed676819dee4d419d8d66d19d6e25419d3606619b9c8681996d3a019728323196f6736196c97d4196926bf1968ee0f19689e57195e483819570811194a9f6819264f94191c880718fa400b18f4e10a18f4153718da7e6718b26e2218a064fc189eabce1877b407187627b3186b8f5c184e84e31843d43e18437671183e4131182077a4181b6ec817d900ce17bee38a
  | 7, 5 => 0x21d8db4c21d6d25821cdfa6821c06e8b21883b572181ace621701c6821658ddb215c2f812156469b212bd532212934402125b16721125065210940e420fb4f1320e11eae20b6d82820aee6cc20a37ff7208cb3242070a08e206d00e3204cfb9c20448ff3202b40b22016bee320134c371fd17d591fcef5c61fce16b31fcadddc1fc1b3651fbd0bc71fa9b9161fa4671a1f90ee121f72fc451f2f304f1ec8714f1e9a33da1e85d81f1e6e6ef41e56cbc31e4df89f1e1b2e8b1e0c97d61df5c4f81df4fadf1df400891de04d2a1dc7c5df1daf8ff81d7550671d48e0fa1d3526381d1ff9bc1d0839f91cfddd5e1cbc51791ca711891ca1fc5c1c92c2ce1c92106b
  | 7, 6 => 0x28f2496d28e9e51228e07b2128d62a6228d427a828d0b9a828c3c87b28b7dffc289d79c2289b697328992b9b2898a3ce285eafc82841347c283f1c4d2817f98f27bf8f032794709c2709b68a26df5c3926d06c1026b609292680428126144d3625f197ff25c57f8825a5bd032597e269257d279f2578e98625720095255cb14a2525ce5d24fce11724d5ba0324cde72424c4815c24bc32c924aa76dc24a4de9024946f0f2485e17f245dbecd2457de7a242a74e02422aaa323efb98523e95a4623cb2a42237b121b233e83e62308cf9f22eebb1f22b12ef022b0f35f22afc1f522804cc5226708832261afbb222a6a2d22272e9b221bd38f21f5914321da3c20
  | 7, 7 => 0x2fb4080e2fa75c792fa0d4092f9ebac62f775b232f4cd03b2f33f4072ef501342ef118992ee11b4d2edd7aa82ea07b222e1f778a2e1add622ded15fc2db8ca292d9502332d8a2b0a2d7eac952d1928f62d0b08af2d0065ab2cfda1512cf45da32ceb381e2cc710002cc6b4a22cbfb75d2ca651be2ca5acfa2c13df762be357312bb7e6892baf016a2baecc1d2b862f342b6d142c2b55b7142b4f10092b411ce62b0c54332b08aee72aff1c0f2ada82fe2ad101ba2ac865b32ac5b9242ab0e0152aafe6892aa950482a71ab6e2a5f79ad2a20277c29f1b85829e3d32f29dab51829c9cb4929bfe79b297cc0d42935e746292d555f290c4662290449ee28fbb796
  | 7, 8 => 0x358231293572de9c3569440b3564cd08355ab1d0354c5427353ffe893535d36d35017f8434d1c21a34d143a234c7ce2534c730bd34c3851934b61f7934b3dda7348ee9a334886c2534824e4b3434cfff342f549533f8bf9833d9a15133c6beda33c0d8fd33b8069c337098c0336f124e3344a17a333fecef331102a833036e7132e95e9632c69f3432c4c0d932c2068732ac8e8132a1551e329a94e1329818b0327cd224325efc573217679231ef11e031be316231b7265a316e3c87315708a1314ce6a1313eddd2311656bb30f9ec0330dac11430c9794130b6d8d5309c69a13092a0e2307c5741306461c7305329773044b9102fedd83d2fd90f922fcb5163
  | 7, 9 => 0x3b02a7df3aefec363aca73853ac456db3ac40a993ac39a043aa265f23a9deb413a9cdd1a3a99cd023a8e31643a5836753a5377493a46f6ad3a458a983a4153e53a1fbb533a16705a3a12271c39bb472c39ad638a39a6d15b3977cb6c39737e133946c71739424cbb3924d0433911179338df448338c17d2738c12eb938baf39638ab2709389e3ae43893beba388ed174387cf532386105133849566838326dc137fd769b37f78b6937f723b837eb4e10376a4f69376907f137635109375c328c371fff31371be02136817d763664453f366071743622fc1e361a875c35dc57f135db239335d7765e35ccf2f835cc150935c4726635937adb358f846f35895b04
  | 7, 10 => 0x40557fc2404a4d193fe16c1f3fc6f07c3faa646c3fa1e0ef3f9fabee3f9c311d3f5fe1ad3f36e8fe3f32ca7c3f25e83c3f23db193f02c1643ef2c9303ef1fe203e9bf4f73e8a1e9a3e7a10813e682fc53e51fe3b3e4848ff3e4191e33e4085f23e2a98cc3e2548743e22f7d83e098a5f3df6acf93de6cc3b3dccbcab3dc8296e3da22b0c3d71fd593d6f2a1f3d6b71c53d4d12c53d051bed3ceaa2313cd4cbae3cc208833cb7623b3ca51e343ca233863c887e7e3c7eb0e93c7bdb083c771e663c6977bf3c5fea2a3c5cd0913c54033b3c3c2a323c05e1c63bfbc27a3be89f973bbb8b303ba453603b9777a23b769f903b62a3043b22fa393b1437703b0bddbf
  | 7, 11 => 0x46f5e80846d9577146cfadf846c1b2c846b676c44698bcb6465ec409462101e5461e683b45df76c645db788245bd00e6459706d34591ff1b457fa7564566e4914561370c4559b20f453795324520d30e451733524516de6e4514c0b4450d58f644e4bf2e44b0b53e448b584244637b7c442c5ec64421a80f440bbfca43ff470e43f41d3943f367b343a70ae543a4a4f943a00a7f437e9152434d0023433fa33f43327a6c432efcf8432c864e43174d544306b86b42fd434042f9159c42d4ec9142b870d04222f01b41eec1fc41ece84641deef1b41c7521f419d374541842d454183d824417ae7e7417604ab41588a4440ffb32940fdf0b840b04b7940a1669c
  | 7, 12 => 0x4e8225634e4532634e42b01a4e31041e4e2ff7f04e2e2ce84e10be834df76faa4de119ad4daa25224d7c1ea04d5415874d1a63024d194e6b4d10dd8a4d08351d4ced57874cd391e84cb2d9fd4cacc4fc4ca53e9f4ca3de694ca0b7c64c8b8f134c87034d4c6e8b1b4c36b62c4c2e2dab4bfbeabe4bb6a0f34b60c5b44b5a26174b4ef6a84b3060ba4b237d8b4afcfe734ae809a44ae58e0c4a97a0934a4cbebc4a07ce474a04c69849f1948249d837ae49cc1a83498aeb90496f5b49495d70bd495a2b5d4909972048c91b3648a98b8848a0c9da48699d504859eb6047c2ddf34798a982478a6e5d47730c86474faf68473a6d92470ecdb24702e8f446f8474e
  | 7, 13 => 0x54617bf95431b23f542a9fec5416fb6f53ed427d5394105e5391b86c53857156537f76e65359b3fb534c3a7b533d603a53272c7c52b8d9aa52b8179652b64cc852b235145271f78f5270ec6c526f455b525ccee8524b30b652368d01522f6d7b522087b8521c2316520a8f8352084b2c51e1ba9751d54e5151cea8ce51750ba6512fe88d510364c851004d2d50fece0850fcb6f250f4e59f50d632f750d022c9509f8ca3508bf315506f7319506db2785048a4f05013ea855011dd4950039fe04fc4320d4fbcef414fadd4194fa4e9104f961a4d4f8b1b0d4f47ef4c4f25ad804f251f904f2308104ef8dc934ee29ddf4ecd1a174ebdb7684e8a2c674e83672f
  | 7, 14 => 0x5a3cffa55a24f22f5a10c59a5a06035559e37c0159d8d2e559cb15b459bf3e13599d706c598f6cca595870de594545ac58fc5c9c58f9f4ac58c2ef5958ac94e158a40ae158a0143c5874c9ef58224c15580cf40058039e4a57e0996b57db40a857c41e7d57b0cc4c578a7e97576511a95718f8f756f73cc156f51c3656f3747f56ed834756e55a4156d3c25556cabbf056951586567c9fe45679d04356498a45563a3637563813515614d31e55fdc57d55fd98a955f8209255eaa36555e7a0d655e3586255d9162255cfbf3655ca84545593c31055784b9c553eb09b553008295529dc49550d954955073dee550243ad548e179a548cc5b55478803b5466d4b0
  | 7, 15 => 0x5fdec53c5fcd3a315fc7fb7a5fae7b465f83829a5f6459b65f4dc09b5f4c913f5f3975ba5f165cf25f0fe0325f0d19ab5f0b51575f084a655f04ab4a5ee0352e5ed1d7c75ec573c05ebaaa545eb355125e8bce515e7bfcba5e6d15f35e531b045e4e7aea5e214a9c5e1f58e85dfc82eb5df298bb5de69a595db7a25f5d9f04085d470a605d3edab75d2de73a5d017f515d00d2a15cc5a5c95cb8336e5c8704475c7c04cf5c47f1045c4617e25c2c90b25be7e2d45bcd8fcd5b96d7675b791fcb5b7034a45b6d297d5b4c7f215b26af105b10def85af33ad65aef23a75aec2af05accf53e5aca5d735ab8a9c85a910ab55a799ce85a757c235a64b4d15a55be6c
  | 7, 16 => 0x66c18c7966ae5133668c78806678e4496673126166704cbc6658320f664a2e4d6603f64965f1537665e5a9e965d9faca657bce9e6564da55655c4e5a655258d664f83f6464d9641d64b7656c6471452064499c766438425e63b72ebb63a5592a639a5bfb63965c286376351f63668026635f225d632a33a4631b9b4d6311e73162d8cb5d62bc2e5c62a89ff7628562b1627d29de6241b5f762387e78623567bb622d0e0961d9161e61cd3b2561c7627361bfce0461bed9f361a87c956178d6cc613ba4ef60fd5a8260dd8b7660d6c19560cfe67b60c8f9b3608f820d6088d7de605f5b23605c2bfe603fd012602bde886013f4556006ceba5ffed7895fef18d9
  | 7, 17 => 0x6c1cce2b6c0ecbaf6bc738476bb6c94b6bab9a0f6ba70ca76b9ca6a46b8cbb396b7a5d706b78b4ba6b3af8516b3017626af0fd6a6ad97ffd6ad963c86ac5e7666ac4e77d6ab0f7fc6aa9d6126a9e81306a876f156a5e2e496a38ec4f6a161b426a08220869f45ddb69cae70769b46fdc69904ec9698f8f776986998d697c5b60697828dc693978f968e6a22a68e6746468e5b1bd68e057d568c3f13e68a3fc9b689eda76688509b6687b5fa5686021f6684f00916821e50d6802b2e767f8c41b67e36ec267d6a2c867d0bec567c3a34567bd3c87679b211f679a9a756773c1ad676ae4a96767de4a6739e7116722ad0067103ec5670425a966e46e6666c490a2
  | 7, 18 => 0x71c6dce271c5b78b715adeae7124adf071155ac470f3945670e8ab9670e3dc6970db175f70d1106770cbec12708c39527084376f707653cd707543f1706fc19e7036c48e7026e8ed6fef05cc6fd024f66fc2e55f6fb2fb396f93c2616f43ea976f1f7e7a6f1b4ff26eec8df16ee55b736ecf3bf56e9f61156e9604b16e9007ec6e83e6036e7696f56e73d1506e62b4746e2c414c6e27620a6e0c2cba6df1abd96da3d86c6da035b16d8340c86d7419c96d72199c6d71deff6d4297ae6d113c856d0d50876d041d796cf10f6b6cdf4af96cd1684b6cca26066cc215b56cb455396c873f416c6ba2ae6c6b07056c453e1d6c40dc156c3062ac6c3019736c2278c7
  | 7, 19 => 0x773025fb772d50a8771e7005771e382076d0c1e376c3c04676bbf7e376b13fc476abcfae76a6eed2769f164276883f0f767b2076766a83c4762fc5e07625fb8f75f001ec75dd0ce375c905bf75c0145375bb541d757b5f077579e848755f4484753c1a057537454074fb6bb774e4177e74c6a80d74c4f4bc7480d24774730a6574653a0474381a627404923d73e7dc1673d2f705739f2b39739d6ef27370e283736c3eab736b23c97366785c73536d5d734d34767348088d73286417731d845a72f14f3472dc8f7572beea2b72ba3b1172ab5f4f72a64171729b2e07723f8fd3721880ec7216aeb771ee52ba71ece1b871ebea7c71d3a02871cfa26f71c71b6c
  | 7, 20 => 0x7d4847ff7d1bcfb67d0176117cf70da37cca0cc87c9f7e7c7c85f1297c6f38a77c2e85b57c1ebfe47bdb22907bd6da417bb243c27bac4d1a7b8055d47b7c8fb07b6ea85d7b3657e27b3164647b1dd25f7b103aa87aebd1707acf1df47acc1eb87abd97ab7a7531077a5716df7a552bc07a4314677a2269da79fc07f679fad49979f2dab479ef6f1079d6185279c6ea4079c3821679c1cd1d799d3476798ccf517976ef16796641d9795752d278f708f978ebe05e78de9bf378db4aa878d8d13c78d0df7878b94480789de8b67881ab0478734632784d1d88782718a1780e15a17806e96477f91bf477c708b577af7d4477a2850277540ede774bfb8677496a09
  | 7, 21 => 0x841371a883facee083f73f8a83b647ca83a64b198394a9d48369a809834f6b1f8346864d833e3f82833c7e948339f19c8302b3d682b0af5c828b9b69828ac9e3826499e88261ddd88247ddc4823c15fd8200dc4781dc083d819ab9cc8168cc8a8157242d8130b34b812d517a810ac0a18103242c80e5759f80df4c1680c5473880b8c97c806fd193805199b4805153838050a21c80458e7c80231ba07fe457a97fda735e7fd996ed7f89bf0c7f69ef527f4a638f7f2d59fd7f2ae24b7f21f4997eef988d7eed37017ede64a67e9e811e7e9642097e6b005c7e62c7897e5eb0787e387f3f7e37c5be7e2ed4767e0700227debcb257de26d157dc1594a7d4a419d
  | 7, 22 => 0x8b2f2b7f8b2d69678b1b39fd8b04dcb88af2be0a8ae2f1388addff2e8ad418d18abc62618aac706d8a8e51ef8a7a9a9d8a5e23ca8a4bfbf78a201d6f89fb74e689e7a54389e0b40d89dea0d689dd480289bf680789934ba9894e9e1a89284873891c294588ddb23a88d6051288b6d63c88ad1ada888e78d4885bec338844fe928838fbc38826a034881a721687e5a18a87886c4b878389bf8738119c870c485c86533b72864f2f8686453eb986412037861a5c81860c2be685cf5b4385c3ded685c3ca7585c0c0e685b6fcdc85b1d8b385a3bc0f85940efa857f377785437c80853db9208521cc8f84f3169584a52c1984689b4d84366cf78428a1a9841cbaf9
  | 7, 23 => 0x91ecb7d991cac90e91b813ea91b5b16291950952912b52079129b39191248d7d90f916c990943691908d554b907751c89071a97c903d90e9901c386b9007e3a18fd5231c8fc4eb5e8fb464b68faa2cc78fa4fb548f98755c8f94fa008f7bf8f38f69047f8f17c7668f088a868ee6b5b58edf64cb8ed6728c8ecc8e8d8eb931e08e902fad8e7230768e46ca478e3d634f8e24afd38e1d627c8de24ce58db99b488d9ceb668d9225708d8425078d7aed198d7742728d3bd3218cd297818ccad26d8cbb13f68c8d50fe8c89107e8c3afb688c35a4728bf16b828bd6858c8bc200e88bbc70aa8bb2b8e58ba664528b832ba38b6a2f168b68343b8b55b5f88b33bd8c
  | 7, 24 => 0x96305e10962b5712961833bc9603f29e95feb81b95cc8b0495c7433b95c62ad995c3b198959ee858956ad3289556175c9553881e95522fc3954d6df6954c91e4954c1bfa954a07bc952c1b2795259173951eb3b894f20c5594e19c77949a1183949410e39493f2d89492ddb2947cc7b29475b1e394726a869466b5f3944dbabc941fa722941f7fc4941f45fe93d56e6b93c41c0193a98caf939c8143938d511f93593a8c9350940a934ff48a9347c93993384e8a9323bdfe931bfd9992fb6e8992e53e3792ddd80692acd3a992a41e069289fbce92646ea3925aa1b3923924e7923619c09234e509922628d2921287d0920b51979202320891f26bdb91f0135a
  | 7, 25 => 0x9ca6bdbc9c6d66999c4f9bc39c44bee19c3461a49c0945a09c0635639bd4a9df9bc623109bb404629ba8ca2e9b65def89b5a16b29b3cd8b89b3429579b0e75849b0132a19af3a5179ab8455a9aa7bad89a9a44729a8bf7aa9a759f419a67f3379a4707359a43ff8699ffef8899b8363499b2b20c99a4bb029972845b995421089944d26b993f1922990e95b299016ebb98f5fe4c98dbb86e98c6cc9598b61d5698b5e8a798a20661989a6e7d9874b75a98455cd79811f11d9811ba8397fd6b5a97e859e297d861f897d1d21e97d1cea797b2375997a3ebd5979e957997956ff49781008d976c89139724c77e9709d55196d01321967edfc8964c72dd96318680
  | 7, 26 => 0xa21667e8a214873fa1f4e361a1e7ef97a1e53f60a1c22db6a18ed7a9a1746973a1745b98a1631c33a15def42a14a8c27a13bd84ba11b5d71a1146739a104f34fa101dc92a0e18795a0cfbfc5a0b0d0eba0a63845a0a58af5a093d74aa07a6a93a05bb1f0a04acc1ea0195ee59fd634209fbed9729fab95ca9fa3366c9f8844ec9f846c869f7bf9f09f67cab99f56ae149f444fe89f2debc79f0c24059e8fb9389e6f30de9e6a3a109e68ddc59e672afb9e60f45a9e4ff7719e48f74f9e33d4ec9debb0569deb9d439ddb005a9dabcbb79daa7bcd9d6001c99d4e037f9d3f16bb9d3df8079d185a189cee05e09cebfdea9ce83a339cd5fbe69cc380299caed748
  | 7, 27 => 0xa8255610a81ce379a7df1306a7de7870a7db6d6fa7ca4bdba7ba6418a79c234da7752a14a7710b92a76cd643a76b4f4da75d1072a747d47ca73369e3a72b3a68a71f544ba7070867a6e4eccba6877131a6768364a672bf8ba66aaf8fa65cb2a4a6375980a6365dcfa61e7dd3a61aec0fa5f87e3ba5f66f26a5ef34eaa5ef21d7a5cc6a95a5ae4bb6a59a240ca57de989a57dc04fa54714f0a53f8738a50738fda4f94880a4d4300ea4b7b929a4900469a46f45c9a4234630a40cf6bca3f6f2dea3ecffaaa3d38329a3bd8ff3a3a74f86a35de210a333f748a32d150fa317fe4ba304b735a2f4105ba296fa28a28a69a4a27497a3a25dcc52a24d3e86a241a4fd
  | 7, 28 => 0xaeec9bcaaeb1faadae7a07f8ae603738ae49084eae08364cadf95653adf62d26adf473f8addc392fadd89541adbb5be8adb3d45fad5c62cbad4fc582ad4fb26fad1aed5fad09eef0acebc603acdd8d93accfe86cacb391a9ac8550d0ac6a27a0ac64da7bac584a90ac203c81ac08d977abf9e0bdabd61055ab94a992ab7128a0ab65e7feab49c28aab17e77baaf7e2b6aab955c8aab60831aaaaab15aa8ba3f5aa6baa8baa6547cdaa63b232aa4f8b80aa452991aa2e3a96aa29db81aa0163e3a99fc019a99d6bb8a9925c3da974f4a6a9744f92a96f6c7fa9536d8da927f774a8d0e661a8cd2faea8cd2c6da8cc5a0fa8a83ea4a89c906ba8757e8da86f31f2
  | 7, 29 => 0xb496566bb4826f84b46b6fb3b4660b32b4603763b457cd60b40748eeb3fa7eaeb3e3cae7b3c24a54b3aebd22b392fd0bb36c0fb2b3686ebfb34d471eb341a868b3129c5ab30f35e5b2ed23ebb299699db274a0a9b22e5d43b2069b61b2003480b1f7fbadb1e9f931b1ce41b3b1b90588b1b80fbab177d426b165918ab1612315b146b474b1418783b1200722b10a3f49b0e3b6cab0e12fb9b0c810ccb0bd8805b0b0c1eab08e7f29b08c3973b085131bb075b182b05b9922b044ba39b03e1077b03b1c5fb00c731faff43d18afedb434afdef203afcba01eafbef88aafb5dacfafa392a4af957413af894757af81c9c5af2bc6ccaf2514f9af2022c0af0f6220
  | 7, 30 => 0xb9cd3fe6b9ca7d3ab9bb368db9a82248b99a9a36b9713336b96455b7b95bf854b941a5deb93a9098b9238bb6b91f90c3b8db78a7b8b56134b8750d6ab82ebfcdb8110090b80431b8b7ec80c0b7ea4c53b7d57de9b7d3b0e4b7c51bbdb7a7f38cb79ae05fb793cbc6b78bd479b74e163fb749d50ab7401fceb732b815b727b69fb6e903efb6e2d1dcb6e02c80b6cf96beb6c4937ab6b24b4fb6af85aab6967739b6837379b66db2f5b63ed77ab63e8ff7b62871f1b6270e3bb6187b80b6142983b5df9bc7b5d9cc9cb5c668b8b5ba85f3b5a15830b5902909b58c339ab581834bb57ac8adb558942eb533f09fb52bb7ccb5216170b4ddd1dfb4b63368b49e1f0c
  | 7, 31 => 0xc0b58cbbc0aefa8cc0aa5d7fc0a94172c0a7fd53c09467eac08bbe84c062bd7dc0324461c00f909ebfdda1e4bfccba17bfb0bb14bf851e63bf653cc4bf5a3394bf1361a9bef99761bec8c63dbea58f36be766b2cbe6b7a3abe54e56bbe3bf042be014fb1bdfcbc5bbde508e2bdcd0c10bdb59ca2bd88ba3fbd7d1a02bd603f2ebd5c6ceabd2dda18bd281e83bd24638bbd16353ebd015709bcf98975bce0ee17bc8cd216bc878051bc1d1430bbe7a43ebbe6e79bbbaadf54bb9f5d81bb6bf353bb5f66ffbb49c479bb151e4fbb067030bad421dfbac6d6c8bab76194ba910802ba5a9b2dba506113ba47a138ba395bbeb9f8020cb9e5b3fab9dd9279b9cec865
  | 7, 32 => 0xc765eae9c75da8f3c722d832c71fc81ac6fe3e7cc6e85493c6d9a3e1c6ca0f67c686c8f2c673f56fc66f5ecac64c00a3c64bb21dc61fa59ec618b608c5a8550ec5a7e8ddc58fd823c53b428bc532c1fdc52e1fb3c52d6e65c524134fc50fba8ac4f3c18dc4f17c22c4e571b1c4c8c1fac4a909ccc492aefdc4828b8bc4775350c46d232dc463bb14c4625886c45b15b3c43bc065c4374b3ac3aa5cb7c3827a75c360deafc35a0575c3101f35c2bf3383c27ec8c1c2427bd8c23b429cc22b236ac2034a76c1ce592cc1cbd369c1b1df49c16eae9ec14fc581c14d8895c1489010c127140dc124aa0ac11a504dc10adb92c10593c9c0e82d6ac0e46e0dc0c3705d
  | 7, 33 => 0xcd4803e3cd43454dcd359d45cd18a10acd083060ccfb2baeccf29522cce0ba88ccc52a17cc86101fcc7a28d9cc6e980bcc67d89bcc676737cc5e9a47cc54468ccc4e89a5cc42fc48cc30f993cc2a050dcbf50b6acb9f0c58cb69ce5ecb50d9e6cb4bff35cb3a78bdcb349801cac93eebcac74dd0cabe2c2bcaa8f2f0ca6a6ab8ca54dc08ca17292dc9d34933c9c45eccc9a3c0f6c978e544c976101fc95ac6c6c93653c2c92b194cc92a98a1c928a34fc90b667ac8ea1c45c8c9026fc8c1c799c89d7b8fc8964421c88c5676c87d6749c87c4895c861da35c85f00d7c840f805c83a8abdc81b12f1c8144c74c8084020c7e9128dc7e4a317c7b9162ac7b58e37
  | 7, 34 => 0xd31e59f0d2fc88f4d2d954e0d2d4b27bd2d200f6d2ca2b1fd2c7c583d2c53f02d281ea23d2818fffd271ba71d24ac501d24558f5d242f8e3d23889ebd2367bb5d22df939d2098388d1ecf0c1d1e29601d1cce4d6d1c7e360d1bac628d1ba769bd1a7ae52d1a41867d17fd6a4d16ca0bed15fd15ad148aa12d130e37ad10ff778d10eeb0ed0f46623d0d31777d0b92cb0d08e006fd07fa50ed062548ecfffa44ecff10b82cfed907acfd785f5cfd6e79ecfd29977cf9d6ffdcf8a526acf2aecf3cf215bcdcf171212ceea398ccee27a34cedf9572cea355f7ce9d354ace9bbdfbce846d20ce8368cace6b659dce5aae32ce4ad0efcdd100f8cdc8ba32cd6d5593
  | 7, 35 => 0xd94804e8d93d87e6d8ed43cdd8d69c0bd8bf10e2d8b7b395d871e3f2d825c4b2d80e38fad80bf947d80abb2ad808765ed7f5b952d7e5e446d7db0a89d7b7ad4dd78489b0d7806269d75e8d0fd71e836ad71460e3d6f560b4d6f1bbdfd6e2b88bd6a4d1c7d687bc3ad65e32c6d616616dd611a401d5fe0fffd5eb2864d5d51448d5cf0959d5b25adfd5a576d8d59f3e98d57f7a4cd571cd3ad558a97bd555b7f7d5484081d4f194c2d4e7b2afd4dfb9a3d4b5a9d7d4aee5e5d45296d2d44455f0d41c3bccd41890d1d40806fed3f88ffed3f580b8d3d3e2c2d3c51035d3a8e0f7d3a57e94d39eec29d39cc05ad36d52f2d36c2b26d35f5289d338bdb8d32414ff
  | 7, 36 => 0xdf273f89df140ce9df130c3cdf0bc77bde8a8201de81e920de6d3adade498400de49630fde41b497de3480bcde165839ddff65f2dd95649fdd89a623dd5c2e0fdd580b4fdd2587bbdd193586dd076004dced4dafdca985b1dc8e32f7dc79da45dc56f92cdc530cc6dc508e93dc46d9ccdc15be7adc14de50dc0b8b92dbff3966dbebff0fdba270bddb9b881cdb94eee6db818df6db4ac3addb39e041dafd2b41daf1b18fdae3d806dad3c4a1dabcacbbdab5fe11daa45531da868036da803c01da6a175ada61dd2cda53f26ada50817dda4f6143da067d68d9fa4268d9e0ee8ed9c6cb2fd9c3afa4d9a14ef6d993629dd984ba31d982c8fbd96bf2c9d95402cd
  | 7, 37 => 0xe3dbf417e398d376e38f2d78e38d9811e37cbfd9e3764d97e3412cc1e32f3b3ce3247725e3245969e3106e12e30df211e2f59de5e2e75c7ce2dcb27ae2d1c9bae2ba2073e2b7708de2b50a36e2a3a791e2785dd5e27552aee25821fce244b55ee2314fc8e22ca416e2295a12e221226ae215d365e2145968e1fa81cde1f74cd8e1e1222ae1d29937e19503d1e1938d46e17ef874e173acfee1631c54e1560784e14d27b3e146d760e1469ddee1410c7ae12ddecce112bdb2e0d36f7fe08a5211e07f22d5e0500651e04d6edde017b384e010dfbadffb16f0dfec8c63dfd0a4c9dfb96348dfa83d6ddfa4a646df9bd708df99d6a4df5e7ba2df38302cdf382235
  | 7, 38 => 0xe9e08265e9d791d3e9d0ea74e9c3c2e1e9a59219e9840b59e96d3b16e9430aa7e940a7a9e93d90ece93b0ce9e935373ae9060583e8e13f4fe8cf8ba4e8aee088e8adb9a5e8a202a5e881f5cbe8756799e847af82e82734c3e7deeac6e7bc1e00e7a7b2fee7965932e78ddb80e7751ba4e76c92fde75621b1e7464db5e73ba6c9e731742de72b167be7253829e6e489dbe6d3c175e6cd35a2e6c57e21e67043e3e63dd496e6341ff9e626c786e5fd94e7e5b41e25e5b161a2e5aec729e5a85258e59e6d1ae59a4bdce5996144e5752c6ce542f83be53126b1e5260c39e5059c48e4db98e8e4c24696e4aea01ae4a07e89e48f5f95e4844c2be458c67ce41a242e
  | 7, 39 => 0xeea663e9eea09446ee9b0dd6ee985603ee91d2c2ee894606ee33f0d4ee12c54dee0b492fee091011ee04b134edf34286eddd9e8feddbee4ded8d83bded7b3b92ed53f630ed27dc13ed26731fed231185ed148f40ed0525e3ed03d35fecfead04ecf958ccecdc5d87eccb1c68ecc5cb2aecc17a98ecaefd5dec87d0bfec83f7cfec4ffe10ec4ae460ec489e51ec3e49e4ec20b13cec19f343ec0e5b5dec027d90ec01a134ebdbf8d8eb9e1840eb9304d6eb905587eb84c763eb706397eb676dd0eb4ba032eb406b8feb222eefeb0a72d0eb09237feab44034eaac3b0bea9c66b5ea8b3a97ea659074ea51b237ea3d9d77ea2c176dea159ccce9eb6b25e9e17778
  | 7, 40 => 0xf5c50b11f57ec026f57b5f99f524d273f517e2e5f4f214c4f4d0f0ecf4a423e9f4a1f9dcf48e01d5f4782ca3f4712702f469dc77f42bd9dcf42435d0f4081177f3e6b4a2f3bae230f3a77070f3a1f4fef3733036f36d6c95f36d449cf367d1f7f34e4c97f34d028ff32a4c71f2eab183f2d02965f2c6f385f29bf981f280ddebf24e026ef245a6a0f205c88bf1fc65ebf1ce1097f1b84c83f1b6377df1aa4a0df195bf85f17c7acbf1784439f153a027f1411580f1195156f0f73096f0e80b01f0d81ed1f0d31038f0a4ef4bf0857a5ff064dccbf047ce9cefa703a7ef8388d6ef5ebb5def3e65bdef37a9a1ef335fc1ef2e9b0fef12d323ef03a8feeee8ad45
  | 7, 41 => 0xfbeba59dfbe1b6edfbce720afbbcb1d0fb9c1d90fb9bbf1ffb898e25fb88fb78fb668744fb3e6e67fb2be108fafd96fafaf9a1abfad792e2fab6ff8cfab47fa8fa25ad8bf9f779d9f9f2d9eef9da0e89f9b38880f9963cc4f983ac7ef97762a1f96395eff9554771f91c22e6f8dbc959f87cc516f874971ff85b0967f82e5cddf81aa65df8037aa5f7f54a0af7ce2a05f7ae3710f7a84e94f7717167f768559bf7568747f75095bbf6fb34a4f6f4507cf6f0fbb0f6e37eaff6b5bc52f6b4fa10f69beb92f68f2ba7f68e4a3df67b5be8f67ab570f660409df65218f3f642186cf61649e1f60f6f16f60e6587f60c94a5f6045146f5ff2455f5ed84a4f5e05dae
  | 7, 42 => 0xffe602bdffd1f151ffc4e429ffb3f673ff86098aff640b3dff4da10aff46578cff3d1588ff1c6af8ff123350ff0402b5feff5658fef2921bfedd3cb7fea4321afe82066dfe7e7e7afe770e46fe6a482bfe559d87fe3cc758fe24198cfdeaed64fdc30601fdb3f8dffd9d02e8fd3ce5b2fcef1659fcbd4b15fcb0afc1fc7614e9fc71364efc510e04fc2978a8
  | 8, 0 => 0x1703b38d16c885cc167ebc1d167506e1161ad833155b070714c25be7147ef837147be17a147387c814445611141f8fdd140ddc32133606d9131d3b5412fd05a512d88d1712c7ac7e12b53745126ac74e11c9fc5911afac1a117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d10bcd6ce10af57190f52f7e70f1c517e0ecd7e060e62c7b30de1f81f0db6ae630db3a33c0d359d660d2e3d660cc838990c041eab0b8daa5b0b8bbf6b0b203b970b15b6280ae68dfb0a9f6c030a4a180909ab8b68093db6800907828d0790ca2a07852a5a07540f0806d33f7405a02dba0426a54103e572760346c6ec020fff7e019bcd0d0132a60a011dc737009cec3f
  | 8, 1 => 0x2b7a0cc62b384c952a9cb8fe2a5066c52a339e2929ac83962990644b292c0d9727a4a97827928aca26c74c062639e6112563fe192547379b24f1d90e24ba3ed6241a19e723fc0e442358f6eb226d9e5f2238b79e21f40ce021da3c2021b4474221a9023c2136416c212bd53220bd10b42085ba6f2039fdd71feab86f1fbe639e1f505e561eb180c41dbf2e791d43fbd41d0c61251c91f0b51c8d2d2f1c7f660e1c1160c61b54b30e1b36540e1ae554351ad3e37a1ac1d9641a52295d1a51558f1a4426601a3039c419e4b47719b15e6819959b0d196926bf194eea6e1917953718b98c20186b8f5c180f157b1803566017c2485d17c028151773f9151742223f
  | 8, 2 => 0x43ee7c4343cb072843a4cbbe438a0115434d744141cd32dd41a234a6414c63494125de8a412582f0411da5b7409e34a4408d4406400015073fd89f2f3fd242ec3fc0243e3f643da43f521ef63f1911403e0800243da141243d9cd9ed3cf2ea2c3ce7d84a3cd4cbae3ca49d893c79d3023c05e1c63b9517d93a97ffb83a4a87f9392a1219387f886f3860df7e37a1d1e4375c328c36aa157736209e1535e8537e35db2393352b3a5933e83ed833c0c90033ac494933833edf3354954533513a6032db8bcc32c96d1e327c9e7a3265f79930b17a1b30a94148307f0a6530797d6f3069bd2d2ff1212a2f1086872ee5f83b2d2b64b72cbbaac62c9d909e2c33b374
  | 8, 3 => 0x563d6c9d560409b255e7a0d6555e780a5516b86d5514da2a54bb11625400b90d53e9ff7853e3298153d9433553ad13b65325690852c6dafb526f455b52377d0751529dc45123e0195111b38450d632f750a840dd506e3a1a505960924fed6a864f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb34def43ed4d476b1d4d2e4be94cfebf194cae6cf64c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc549e5240849dfd6194937a4af490e14d7482cc71147e5621747aec13b479295b9477294e646e757da46d9577145c57163458b61604541e848452bb7f644aae8624488eff644333198440fed9243fdcee4
  | 8, 4 => 0x6bf2d3266bee9c076be3cd786b3d020a6af4746f6a866f276a75398c6a314b0769da45856999900369904ec96986998d690b8184690b0d3968f8c50e685bd80f67a3692b679e3ab86716b473664b1a336640f86d6608c413655e0be1655be55d64ede01564d6e24c64bb1a68644d152063ff7f4763ce023662a89ff7621b7fc5620d6f8d619f6a4561318505611f665760c081b760965ffb604bbc7e603fd01260364b426001d5a75e4f53365e4e7aea5e471a635dfdbd4f5cfc81f05c6c86d75bf8a09c5bcd8fcd5b8a9b545b1760205ab5abb15a4482815a24f22f59bf3e1359428c4e592b668a58bcfd2358652e3d57c4634856cdce4e567057c4564fc878
  | 8, 5 => 0x82fc96368260f22981a2fbbd814773118129707a8128f3f38124f5e780d29a397fbb0c1d7f82a65d7ed5e67c7e2a903d7db0481d7d57e2b57c40e7c27c1b05047b4367897ac3e1087ac297f57ab727867a5bb7ea7a5ac6337a51c30479ff8fe979fc07f678d7caf178ba6f2e779b444e773a3b4c76e1ad9c76cf8eee7673e45e7663a7c67651891876374ac775b7bbb07584e273749a204b745985b3742c1b037414985b740279ad73f742fa73793d247278be20724ff73c71801e44712a2db970e422b070821968706ffaba705b213270519bba700149d46fef2b266f321f156f1f7e7a6ee55b736d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad2
  | 8, 6 => 0x960bbbd995f9626495cb9afe95b97c5095a70165959b5dd2958aec45956af0e495546bd094ea2150948431fc9477c9879452b81d938d511f93080b4c92e1305c92bd460992a93537928a057692427637923c767591ffdd0791505196909701198f95124e8f66a91b8ef8c9ee8ed4acb68ea1b5b78e9d72eb8e5c135a8dbf9f568d4f66ca8ca877188c53b6888c27a7848b9a7c8c8b659dc48b1d15ca8ac1d3288911bc2488f2ca4188a3b6dc87a84624877f470c8726336286bb2776868acfaf867440dc861b4d85861a5c8185cf5b4385b3ccb185a3bc0f85823cea857f377784135e958402ce3784013fe783b31a7d838f9fac836cb1a6836a9b7e83199136
  | 8, 7 => 0xa906a98fa8fc3611a8f48ae1a8dc75baa888922ba7697e48a6ea9da8a6bea662a64e8b36a648124ca643b4c5a61c3eeda5c5513da5937c4ea57263d1a558841ea549f6c7a5312b42a52b97c7a4c9dd97a4c92733a451de4ea3dc3944a3d3d878a3bebdf8a203df1fa185d949a12b7e51a0bdc985a08ce91fa07a6a93a05927dda039bc45a022680c9f9b20929f36c9de9e86591b9df24a1a9de491ff9dd97e959d717a869cf9c3bc9c6b500d9c31e4e49c26fc249c0a3ca09bed4a379bca85189ba44aeb9b4c7f429b237b5799d4553f999e3acc99661cd8991cda3d98e639c898c8770b98a7fe43989ed46797de4ccf97b3be83977c745d96f519d9966e67f0
  | 8, 8 => 0xc242cba7c18ac36bc0edcc81c09467eac08ae272c088584ac02126d4bfeb7902bfb0bb14bfa320febebd2cbbbe769f18be2c3e52bdb79b24bd95ab3dbcc844cbbc41653bbb553d6fbab4727aba7a062eba53eca2b9fc0058b9c192a0b981579cb940c30cb93140c9b9046fc8b8db3bf4b8b93da7b806c79fb800f691b7f96484b7794bf6b750509fb6e02c80b5611d4db536f93db51da5ecb41a71fab3ef6d88b3c7f7b0b399a266b25ec8e9b1f1f8aeb19f34c8b1838f47b158ad0fb14a7c74b0bd8805b0316723afe37ca7af7aafbbaf359018af1d0a4eae6ff2a8ae5dd3faac584a90aba98afbab858806ab2b8525aaea7c7eaa70fe3da99d0106a91c00b9
  | 8, 9 => 0xd6a4388cd676da41d6494dafd6363344d58f793dd4b4a79ed428db12d3f99519d3f12e28d3ba0645d358ca24d2b37aa2d277431ed271ba71d23eabb7d175aa0ed118e234d0c3bd27d0bc3a17d0ab1f49cff609b7cf7791e2ceca0d03ceb7c1d8ce904c00cdef810bcdc8ba32cd9702facd79adfbcd52d7cdcccd458fcb884e68cb5da1a9cb41d630cab0ad57ca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c9ad816cc98e47ffc972257ac88323f1c87c4895c82a4e78c7abb727c77d5d96c76b3ee8c753aa54c74aa3c2c6dc9e7ac6457565c613a061c5ca4838c58557c3c5825014c52d073fc492f2f4c47d69b0c3827a75c33bcbb0c3101f35
  | 8, 10 => 0xeccf062fec9f0221ec663512ec58a0dbec01c0ebebf3dd49ebed4b1aebeba476ebe13684eb5bd121eb5881baeac36ef1eaac3b0beaa4dc92ea36d74ae9f6ba3be9b88a37e9a9cac8e95ac8b5e8f3ed30e8a9e5dbe6c3db03e68136c5e5563db7e50d18f3e4ee680be45de151e3a3bb46e3412cc1e337d007e286305de2182b15e1f09bdde1edd638e1c02f6ee0b0bd65e042b81de03fa7b4dfcb65f5df0b1436deae0fc1ddce86eeddb2f137ddae2572dd44ebefdcf66048dc06615adbe0235adb7c6105db4ac3addb2c04c2dae1e332da70651bda5e734eda025fd3d9e2caf7d992242bd963f390d916e5cfd7cf11d9d7c3a15ed7a6873cd7a32b09d71460e3
  | 8, 11 => 0xff89d50dff33d146ff123350fee73185feceb7ccfe87aae0fe5a0e72fe09dc14fdf7bd66fddc089cfd76da79fc4e4806fc453af5fbcfa734fba0a51cfb3c38d9fb25dc2ffabb6945f9d0f0ddf8efc2edf8437cc5f8037aa5f7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef779aaaaf6a010b9f5b49804f4ed8e48f4c886ecf4b6683ef46969daf4643038f3caa704f36e4cfcf29f8f19f29bf981f28c5bebf24622c7f2084b3af1de1c4af0715766f071128befb5a3deeee8ad45eee28738eeb98278ee9a4055edbd194fed6973f8ed070007ece124dd
  | 9, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871deb158ad0f9437159c8ff96af68f8b65ae8302b3d677cbd18269904ec944efaef63d084ce717a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x346220860000624c4410c00008c18a62180001444310d300002286218a6000053104414c000020988821805741a314c440100208829886000061115300c000000000000010010c5110d300ec0820b080803c0214d410500400000000000180104310c5300ae83482a08803d8104161010052a6c082202008000000000002ec8800b08280200008c4410c0000c21aa8018000000000000030030886a18601d910016105004008628886980000c4450c53000002c62208600000000000000c0000000000017650005901401
  | 5, 1 => 0x23062988600000000000000fb28602c86a0080184454c03000031882a08600000000000000c804a1a820a008014c411053006a0808a0828020000000000010006220886980764c0058c1401003086aa00600004114c414c000082292621802504045041401
  | 6, 0 => 0x8a18a400000011530080000000000108100000000061020000000000006000000004840c0007082011808000a450c1301000826a10a602001000a104c04008c18207180800005310120000000000242060046085038c0400000000000000000355002000000000000006004310d018c04000000403100000000000610300014a2a026020000040038800000000c09100000000000000400000a01884020000115018800006c082201808004010481301000008621a40000000000000000000000000010011500881301
  | 6, 1 => 0x42040025012104c04006c08220180800000000000400000000000080001841008c0400000000000180140104853010022805082602000000004840c000000003081800000000610300228209826020060085204c0400c021a8098080118214063010000000000006000000e410800000000000001800d542500301000000000000800000c44108000000208209000000000000003000000000c2060046041204c04008c82c60980800000010010300000a01884020000012310800008602c869808000000000003
  | 6, 2 => 0x1c2040010495100c040000000000018000000006102000000101c400000000000840c00000000000180000150122000000000004204005600a104c04000000000002000000000e1020012a208806020000000000000000000000001800000001210200000000000040056012304c040009082201808000635041301000000001c206000000001840c000000009081001051050430100000629884000006895100c040000082621000000000000000000006aa0040000000000000100000000000000000000000003
  | 6, 3 => 0x4000010d018800008a80460180800002540220000000000000020051041434c040000000000020000035500200000008a08240000000000000000000004031000000000006103000004a9884000000000000008000021a86100000000000000300230a099260200000d40148000020014209808000000000000002000b20260200000000000100000000030818000000000002000808a88260200000000000000000000010818000000000002000008681c40000000000000000000000800818000031104200
  | 6, 4 => 0x4000000001840c004c88003180800000010010300000000000060062145404c04000000001081800000000000300000000000060000002410800000702440980800000000000200000a49884000051085204c04004a024209808000010012200000008201c4000010114104c04000020080900000000000000300228050826020000000048408000012a01100000000000000000230a29826020000006038800008a22a209808001a350413010013220804602002540e100c040000000090818000000000002
  | 6, 5 => 0x9004400000000001040000c6292809808000000000002000000900c4000001812028c04000002420900001414350c301000000000c2060035441400c040040982601808000010440200002928a1826020026041100c040003024409808010c1050d301002b00508260200000000000000000288809000000000000003001288a882602000010401880000000000000100006350413010028a0918260200000d540080000600246098080000000061020028aa21826020003812028c040000000010818000000000001
  | 6, 6 => 0x1c2040000000000000008c18207180800060480a3010000082988400000000000000400000000108180000104c420000000000000060015454008c040000000800818000004802200000006a0824000005414018c040000000000018000043412200000b20a00c6020045141214c040000000000020000000002103000000001c2040025114104c040000000000000000000812200000008a980400000000e0088000000024621000000000000003000000b188400003540a104c04000900407180800c1028c0301
  | 6, 7 => 0xa21824000061149404c0400070140318080000524c4200002306080c602004300a434c04000000007081800d425441301000000000000600000041048000000024209000000e415043010000000004200000000001840c000000000001800004104020000000a221a400000005400880000000000000200000450c120000000000042040031041314c040000000090818000000000002000004a9884000010114104c040060814601808000e00806301000006018240000018d4214c04000500407180800001040e200
  | 6, 8 => 0x1420804602000000040040c00091a8209808011910402301000000000c2040036095104c04000000000001000000000000200000a2202400000000000000c000000003080000000000000300000208044000000000000008000000000001000981044030100000200824000000000000000000000000002000000000000400000000000040000000000008000d22a601808000000012102000000000000800000000000080000182601000000000000004000008220a400000000004840c0009082011808000000000001
  | 6, 9 => 0x35514104c040000082201000000035500200001a80508260200000000000100000000000010000000000003000008a980400000000001840800000822010000000000121030000000000004000000001840c000000403100000000180e200001b28a00c6020000114304800000018a62100000d810481301000006218a400000000000000c0000000000010000000012103000048a1826020025114104c040000228029000000000000004002326a00c6020036441100c040000202801000000000006102
  | 6, 10 => 0x622084000000006310800000020886900000000000e10300000a2182400000000000840c00002180110000012350413010000000024204000000000000400032826498080188514c1301000000001c2040000040104800000000000001000000000e103000006a80c400000000002840c000022820900000003500220100000000242040063115104c0400000000308180000008c4200000000000000600001004048000000208829000001a314c4301000000002420600000000084080007282649808011810402301
  | 6, 11 => 0x40006905410c0400000000308180000350412000000c6aa0060200460d5104c0400000000000180040058413010022a8a00c6020000144404800002082c201808010c43406301003188a9026020065085204c0400000000000100115104c0301000246a08260200000000184080000000090818000010041200000000000000600000000084080000000000008009510440301000000900c4000061115324c04000912a20180800004350c2000000082a084000043016434c04004c08201180800d525041301
  | 6, 12 => 0xb2084000050141214c0400002888690000144104c1301003284281c6020000000000004000000009081001181040230100000a22024000036041100c040000000010818000000006102002306a902602003500a104c040000000000000000000000003000008a0824000000114104800000000007081800d445441301000000001c204000010d41080000000000908180000310c5200000008a0824000056012104c04006a282429808000000000001000002080c4000040441400c040000000000018000000904200
  | 6, 13 => 0x6000014c4148000000000000000000041041200003028480c60200000000184080000000000010000e00881301001b20b10a602000000004840c004c0820118080000000000010000001080400000000001840c00000a8071000000000002103001a88a0826020004802038c0400000000000180012350853010000000000006000000000000800c22826498080000450c52000000000000006005240e404c040000000070818000000000003000344a88060200000c41008000000000070818000000000003
  | 6, 14 => 0x148a1826020010495100c0400ac024209808000035406200000000000c20400000413108040000000010810004103806301000000001c2060020402018c0400001a82090000000354062000000000000006000000000000c004a1a820980800400584130100000000042040020514304c04000000009081000d910402301000820b080602000011431480000c2982601808000a0080e301002304a882602000000001840800090040318080000000000030000c0901460200000000000000000024621000000004841200
  | 6, 15 => 0x242040026415018c0400000a80910000000350412000000000004204000000203880000002282090000000000000040020a052086020000002310800000000000001000120080e301000000000c2040036041100c0400000000000000012350853010000000004204000000000000400000000000200000000000040020a40a086020000002018800000500403180800001040220000000000000080030016304c04000028886900000005310520000000000000080020495410c0400ac024429808009510440301
  | 6, 16 => 0x28286a18602000000004840c006a82440980800024508530100000000042040000000038408000001c0310000000104022000000003024400000000000840c000028886900000001500e20000000000000060000905410c040000000000018000000806200000000000000200000000000080000000030818010135500301000000001c2040035114104c040007004031808011905841301002180121a60200000163108040000228209000011545002301000000000000400001444348000000004091000000003812200
  | 6, 17 => 0xca290260200350d5104c04000029882900001845250130100082a010a602000000000000c000022a6010000115018c03010000000000004000000e41080000001aa0310000000009042000012a208806020010495100c04000000000001000000000e1030001c8020260200000000000000000000010818000045402200001286a082602000000000000c00000000000180000000000020001ca2902602000001231080000c010a4098080000510c12000000086a0840000000000000080000000030818000000006102
  | 6, 18 => 0x200824000026041100c0400409aa801808000000000002000000000000000000d41048000000000200800000000000004000004a804400000000001840c0000000000020000000000003000002a01c4000000006410800008a98260180800000000000200000a22024000000000000008008621a409808000000000003003106a882602000000000000800000000000200100404063010010aa2102602000000004840c00c422a20980800000001210300208a0a0a60200000c1300800000000003081800d810402301
  | 6, 19 => 0x308a09926020000000000000006c28a409808000040101200000008220a400000000040040c00860048698080000000000030002462988602000000e048800000000000000800004340220000000000000020052500404c040000000000000000010504200002326a102602000000000840c000002407100000000000e103000146aa0060200000953108000000000010810000000002102000008621a4000000000000010008601486980800001501220000000000000040046416104c040000000070810000045041200
  | 6, 20 => 0x1c206000000000000c0000000000010000000904200001b02080460200028c5310c0400ca082071808000000002103000000000000600000000084080020a80429808000000002102000006a08240000354d4008c040000188869000000000806200001288a0826020000895100c0400001a8209000000004806200001026298860200000000000080000000000018000045041200000000700c4000060509048c0400000000908100000304c0200000000000000400000000184000000000000018000000000002
  | 6, 21 => 0x18020982602000014c414800000701420980800410480630100000000000040003945404c040000288869000000041504200000006298840000000000000100000082201000000000000002001b0a29026020000000000004008c082201808000000002103000002081c400000000004840800010240518080000000061030000000004206000000003840800000008008180000410c42000018a6a80c6020004841038c040000000000020000000000002000002a0244000000812204c040000228011000008535041301
  | 6, 22 => 0x28a8a1826020030114304c0400000000000180000450c5200002306080c6020046041038c04000000c821000000053101200000000000c204000180a104c04000000409100000981044030100000622084000001945404c0400000000108180000000000020000000000006000000040040c00011a8429808000045406200000000001c2040004802038c040000000000018000010440200000000000000800000000000000000202801000000000006102000322a0046020010041038c04000000000000000000000e102
  | 6, 23 => 0x6200c400000000000000c000000000001800981040e301000006098040000000d4214804000000000001800d905841301000000020020600000000000100000288609000018d450c130100000000000040000905410c04000021a0710000000000000030000000000002000010431480000001a8209000000645041301000008a182400000000000000c00c222a409808000010041200003282081c602000000000000c00050040718080000008c42000000020804400000000000000800002188690000002450c1301
  | 6, 24 => 0xa2182400000000000000800000000308100000000000000000000004204000000040040c000001c82100001002050130100000000000000000144404800008a814601808000025402200001a88a10a6020026041018c04000000802900000000000610200000209884000010041038c040000000000018000000000003000008600c4000045041214c04000008220100000000000000300000000242060045481300c04000020a8210000000000000000000000000008000000003840c00a282440980800000000e102
  | 6, 25 => 0x6000010541080000c628a8098080000000000020000000000004000000000000c00001886290000002504c930100312609806020000144304800008a80c601808000000012103000000000000000000064108000000000000020011905885301000000001c206000000000840c000012a6210000000311042000000020a084000000114304800000722820980800000000210000230a290260200000000000080000000800818000a40101301000008a08240000000000184000000000000018009951081301
  | 6, 26 => 0x80035402400c040060a8086980800120380630100230a29026020043002434c0400000000000100000000000020000000000002000000000001000000000308180000511012000000000024206000000000000c000022a03100000000000e103000006a0824000000000000000004c082071808000003840200001b20b0826020000115018800004c82c209808001a4504130100000000000080000041100800000001c0910000006450413010000080a004000000000048408000018a6210000000008c4200
  | 6, 27 => 0x2080c40000250d4104c0400000000108100000310c5200001a86a80c6020000000000010000000407100001853040630100000000000080030406300c04000000020080000000380620000000000000040000016410800000701403180800001040e20000000000042060000000000010002012a20980800951044030100200a2a02602000000000000c00000000708180000000121020000c4081c60200000d4104800000002c409008000625041301000002000c4000006454038c04000728a609808000000000004
  | 6, 28 => 0x40004841100c04000701403180800003110d2000000000004206000000001840800c229280980800000000610200000000000060010412028c0400000040710000000254c4200000046298860200604c5310c0400c21aa409808000010406200000008a1824000004945404c04000000000002000000000610200000a000c4000025514104c040000188821000000000000004000000a80c4000000016310800000d1aa80180800000000000200308a09926020000000000004000000c621000000004841200
  | 6, 29 => 0x70810000000000002000006200c4000000000000008000002c209008009905841301
  | 7, 0 => 0x6000000220480400000280910000000008c02010000000000004000001401880400000008088000000000c010000000a21824020000000000000000020a82100000000000000300000000000080000000100400000022842900800000010d10000000000000040000000410400000022a03100800004504120100000000042040000000000008000000000001000000080e201000004a880402000001501880400000000000180000000000020000082a0840200000d42148040000282861008000045406201
  | 7, 1 => 0x24204000000000000c00000000000000000000c410000000a2192402000000031440000001aa801000000000000002000006aa004000000140424804000019203100800000480e20100000a298240200000d421480400001aa8010080000000021000000000004200000000003840000000000000200000435042010000000004200000000a304804000020a031008000045406200000006298840000000000184080000000090818000005901201000006aa08402000010d4308000000200809008000000000003
  | 7, 2 => 0x2000001501880400000000000180000000000040000086a184020000012008804000022a601008000000000003000000000000400000020188040000024071008000000000001000008a98040200000020388000000000000018000035041201000000000000000000d404880400000aa8010080000028022010000000082200000000000000c00000000000180000000121020000000000006000000a0088040000000000010000025440201000000000000600001000188040000228031000000000006100
  | 7, 3 => 0x4000000000000c00002928610080000355002010000000080200000000000000c000002480900800000000000400000000042040000094104804000001c82100800000000000200000000242000000105410804000002401100000000000000300000002182000000012028804000000000001800000480220000000000000000000081038804000021a861008000000000002000000000000800000000000100000000090810000000006100000000000000800000000000100000000000008000000006100
  | 7, 4 => 0x400000004304000000000030800000000000002000000000000200001050388040000000030818000000006103000000000c204000000000000c000000009080000004350c2000000000082200000009531080400000140710080000000061020000000000006000000000000c0000288409008000000881201000008a980402000008143080400002008090080000000000030000000000000000000001840000001020710080000355002000000080202402000000e018804000012a03100800004340e201
  | 7, 5 => 0x121840200000000000040000000010818000010402201000000b102402000000000000c0000000868800000000000002000008020240200000c130080400000006208000000000061020000000004204000000a00880400000148610080000000000000000001218402000000a0388040000024071008000000000003000000018a200000000000000c000001409100800000000000000000000822000000100404804000022807100800000480620100000000000020000000048408000000000001800000000e100
  | 7, 6 => 0x2a8044020000000000010000000001081800000080e201000000000000400000c53108000000000620800000000000003000006a10a4020000000400400000001c031008000000000000000000000000800000004104000000000000018000002901201000000000420000000810188040000024609008000000000003000008680c40200000122048040000000000018000000000000000006a00c402000000041040000000824290080000000000020000003208402000000000000c000002c209008000000000003
  | 7, 7 => 0x609024020000054008804000021a861008000003806200000000500c40200000120188040000000820800000004806201000006281c402000000000000c000002407100800000480e2010000000000000000000000000800000000308100000454c0201000004a80c40200000004304000000004621000000000006100000004a988402000000004840c00000000000000000150022010000000000004000000000000c0000000000010000041406201000000000000600000004004000000000010800000000000002
  | 7, 8 => 0x182200000000000000c00001aa801008000000040100000006a10a40200000120088040000004031008000000000002000000018020000000000484080000014861008000000806201000000000000600000120388000000024649008000000002102000008020240200000c13008040000292809008000035041201000006a80c402000010d4248040000000000020000035012201000008600c40000000003104000000000000020000000000004000000501c4020000016434804000000000001800004500e200
  | 7, 9 => 0x4000000000840800000042010080000000000040000000024206000000000000000000000000080000008062010000009004402000000001840c00000000908000000028c1201000000000000400000d4008804000021a8610080000000121000000000000004000000031040400000006208080000314c4200000000000000400000000000040000000000008000000100103000008a18240200000c5310804000000407100800000000000400000090044000000000000010000021a609008000042412201
  | 7, 10 => 0x8001c400000000010040000000000108000000038c92010000000000004000000000000000000140310080000028062010000000000008000000a038804000021a071008000000012100000008481c4020000000048400000000000000000005150920100000000000040000000410400000000086880000000000e100000006280c402000000000000000000a8071008000000000000000008a80c40200000411008040000000000010000000000003000000000420000000000384000000000208800000000002100
  | 7, 11 => 0x400000000384000000000000018000000002102000008a00440200000000000100000014011008000000000004000000000000600001150188040000000000000000000000002000004a80c4020000002018804000001c82100800000000000300000a290240200000000000080000288809008000000000003000008482440200001413108040000000030810000000812200000006a8804020000012018800000000407100800000000e102000008a18240000000120088040000000000018000041504201
  | 7, 12 => 0x4a980402000000004840c00000822010080000000061030000000000000000001240480400000000000200000048c5200000008a0824020000000000010000001c03100800000000000400000091824020000000414400000001c031008000000002103000008a80c40200000c531080400000828210080000048412010000000218200000010503880000000040910000000000000040000000000002000010d0488000000288849008000000000001000002081c40000000000000100000000090810000000000003
  | 7, 13 => 0xa00c40200000d540080400000000000080000000000040000000000006000000000001000000000000080000029002010000000000004000000e018804000000000001000003140e2010000009180400000000004840c000008220100000000190420100000629884020000000400400000022842900800000010d100000008000c40000000000000000000082649008000002802201000002a00440000000140188000000000820800000000002103000008680c40200000164048040000000620800000042406201
  | 7, 14 => 0x1c200000000000000400000000000100000454c02000000000024206000000000000400001aa80100800000480e201000000508240200001050388040000000010800000045002201000000910240200000d4204804000000464900800000000000400000031804020000000008408000000009080000000000e102000000110a4020000115300800000020a821000000005841201000000000c20000001050188000000082011008000010406200000000020a20000000162048040000000030810000020501201
  | 7, 15 => 0xc20600000c501880400000000308180000000121020000001180402000000000000c0000000000010000000100100000008a10a402000000000000c00002888090080000304c0201000000918a4020000100404800000000480900800000010d100000000000000200000d50188040000024011008000000000000000000910a402000000003840c0000000000000000000000003000000000820000000000000000000000608800000002901201000000000000200001004048040000200809008000000041100
  | 7, 16 => 0x4000000001840000000008008180000000000030000007202400000000000000c00001a842900800001040e201000000018820000000c5204804000020a03100800000000000300000011024020000000038408000002407100800000000000300000609804020000000000010000028a6090080000000000020000000000004000000000000800001a820900800000000e102000000000000800000000000080000000000000000035041201000000001c206000000000000c0000004409008000045041200
  | 7, 17 => 0x500440200000c531080400002286090080000000000000000000000006000000001840800000240110000000104402010000000004206000000000000c00001aa0310080000104402010000000024200000000000840c000000000001800000001210300000000042040000000048408000002c8290080000000000030000000000006000000000000c0000000820800000000000002000000000000400000121008040000000070818000000000002000000501c40200001153248040000004071000000003840201
  | 7, 18 => 0x800000d410480400000000000100000450c1200000000900c40200000540388040000000000000000000000002000000000000000000811008040000000030800000000000003000000100c402000000040040c00001880310080000000c01000000000000004000001203880400000000000200000105092010000007080400000000a3148040000000000010000051481201000000901440200000003004000000000090800000000000002000000000000600000000484080000000000010000000000000
  | 7, 19 => 0x1024402000000000000c00000000108000000000000020000000000008000000000000c0000000000008000000000000000000021a20000000000184000000000808800000000000002000000021a20000000000000040000102091008000000100103000000100c40000000d42148040000080031008000040406200000000000c2000000041018804000018a6210080000104402010000000000006000011530080000000000000000000254c4200000000000000400001153008040000004621008000043501201
  | 7, 20 => 0x4000014542480400000800310000000401012000000000000004000001642480400002008090080000454c0201000008a082402000000003840c000000001080000000000610200000208804020000000000008000002464900800004350c20100000052004020000002018804000022a011008000045041201000004a9804020000000048400000020a0910080000350412010000005080402000001220480400000000000200000000061030000000000004000000e0188040000000070800000000000004
  | 7, 21 => 0xc2060000000310400000000080080000000000000300000a4a0240200001153008000000000000000000000000003000008a10a40200000020488040000292861008000000000000000008a980402000000000000c0000004629008000000000001000000120840200000d54008040000082869008000000006102000000100c402000000000840c000020a821000000000000003000000900c40200000000000000000000820800000002812201000008a18240200000000000080000014011008000000000003
  | 7, 22 => 0xa218240000000d54008040000004031000000015500201000000000420000000d5018800000020080900800000001210000000000000040000000000008000028a80900800000000000400000a0992402000000000000c000002407100800000010410000000a018a40200000000184000000000808800000000000003000000000000200000000000080000102801008000031006201000000018820000000000084000000000000020000000002100000008a082402000000000001000000040910080000058c9201
  | 7, 23 => 0xa098840200000120388040000000000010000000000002000000008220000000413008040000000000018000000000003000006a90240200000d41048040000228409008000003806200000000000000600000c10388000000000000018000015012201000000520040200000000000040000000000020000025440201000000a01c402000000004840c000022860900800000001210300000000000080000095008804000008003100800000010510000000000000060000000038400000028a409008000002905201
  | 7, 24 => 0x8a08240200000000184000000000010818000000000001000000000420000000d40088040000000000018000004881201000000900c402000010d048804000001c82100000000010410000000a099240200000000000000000000000010000000000003000006200c402000000000000c00001aa209008000000000004000000000000800000d4104804000022a6210080000000000030000000000006000000040440000000006008000000314c42010000005004402000000001840c0000000000010000000000003
  | 7, 25 => 0x188200000011400880400001a8091008000000000002000000901c400000000010440000000240510080000000c4100000002090a40200000000000080000004609008000000000003000000001c206000000000000c0000000070818000025440201000006200c4000000115300804000018a6210080000000121000000060980402000009510080400001820310000000000000020000086a18402000000040040c0000000070810000041412201000000000420000000c13008040000000010800000000012103
  | 7, 26 => 0xa410804000000c8210000000050062010000080202402000000e4048040000000000018000000000000000000008220000000000000040000000608800000041481201000006221a402000001403880400000aa60100800000010d100000000000000800000000000080000000000010000045085201000000001c2040000095100804000022a0310080000314c4201000000000000800000000000080000000010818000005406201000000000000200000020388000000000820800000000000002
  | 7, 27 => 0x1c200000000a414804000028a609008000000000003000004a980402000000000000800000008208000000000000020000000000000000000001840800000aa601008000000002100000000000000400000c531080000000000000200000000000030000000182200000001200880400002280110000000001001000000000000004000000004840c000001c821008000051109201000000000000600000c5310804000000000001000000290d201000000000c20600000120188040000000000000000015012201
  | 7, 28 => 0x609804000000000310404000002c4290080000000000040000020880400000000031040000000000000100000000000040000000000004000000000000800001020310080000000000030000000000008000001202880400000040710080000450022010000000000008000010040480000000000000180000000061020000000000004000000e32480400000240310000000250412010000000000006000000e01880000000a801100800000000e1020000020880402000000e0188040000024629008000000006102
  | 7, 29 => 0x4000000000000c0000000030800000000000003000008a804402000000a01880400000000000180000000000020000000000002000000000000c00002808690080000019042010000000000004000000000001000000048610080000000000020000000000004000000001840c00000040710080000000c01000000000000004000010101880400001a8429008000000812201000000000000800000d5018800000002c429008000043006201000000a01c400000010c018804000028a649008000000000002
  | 7, 30 => 0x80200000000000000c0000000000018000000000002000006aa00400000000000000c0000000000008000032406201000000518a4020000000310400000021a091008000000000002000000120240200000004304000000000090818000005841201000000000c200000000e018800000000001080000000480e201000002a0044020000114018804000001c0310080000150122000000000000000000004103880400000240710080000000021030000000000002000000a0088040000000000018000035402201
  | 7, 31 => 0x5004402000000000000800001a8429008000000012100000000100c40200000120388040000000828800000000000002000000001c204000000000000c0000000000000000000000001000000000000400000003004000000000000018000000000003000000002420600000000000100000000000008000000000002000008a9804020000000018400000010a0710080000000000030000000000006000011410480000000000000200000058c9201000008a1824020000000314400000012a031008000042412201
  | 7, 32 => 0x24200000000a038804000001c03100800000000e100000000001c200000000000000c0000182031008000004806201000000000c2060000041018804000022842900800000480620100000000000080000144424804000022a0310000000048c02010000000208200000005403880400000000000180000000061030000000000004000000040040c000001c031008000041412200000000000000600000020388040000000000018000000000004000000101c40200000000000000000024209000000045402200
  | 7, 33 => 0x101c40200000004144000000000010800000000000003000000900c402000001231480400001aa0310080000000401000000000000000000000000840000000822010000000450c1201000004280c40200000411008040000212071008000000000003000000000000400000000000080000000070800000000000003000000521a402000000e0188040000182071008000041504201000000001c206000000230480400001826010080000514c12010000001102402000000a03880400001a8209008000000000002
  | 7, 34 => 0x800000023248040000000000000000000000000000000000000400001050488040000200809000000000000003000000700c402000000000000c0000000030818000000000000000000000420400000c130080400000008208000000000000020000000000000000000e018800000000007081000000000000200000a220240200000000000100000000628800000000000003000000100c402000000a0388040000028091008000000806201000008a08240200000020188040000014821008000000000003
  | 7, 35 => 0x600000000484080000082201008000000002100000000001c20000000000000100000082071008000041504201000006a082402000000001840c0000000000000000000002100000000018820000001150188040000000000008000030406201000000001c200000000000000000000000000200000505052010000000000004000014543080400000140310080000009092010000000000006000000001840000000140310080000058c12010000000000002000000004840000000000000180000028c0201
  | 7, 36 => 0x218200000000a0188040000014629008000000000004000000918840200001454048040000000000010000000000000000000000000200001403248040000000000018000025504201000008681c40200001141048000000000620800000010485201000000000000000000004104000000228209008000045006201000000000000600000540488000000000000018000000000004000000b202402000014420480400002120310080000104402000000020880402000000040040c000010a409008000000000001
  | 7, 37 => 0x8a98040200001403148040000000010800000000002102000000000000800000024008040000024011000000002905201000000908040200001443248040000004849008000000104100000000920240000000000484000000000000010000004841201000006a10a4020000149404804000012a01100800000000000400000000000060000000000004000000003081800004500620100000000000040000000000008000002c86900800000000610000000000000060000000010400000000001080000005250c201
  | 7, 38 => 0x6000001210080000001aa201008000000000004000000000000200000540388040000000000008000000000000000000000000400000000000080000000090810000045041201000000000000600000410088040000000000008000000006102000006aa00402000000000000c0000282821008000000000000000002080c40200000024348000000000010810000000012103000000000000600000000000040000000000018000000000003000000901c40200000000184000000000800800000000000003
  | 7, 39 => 0x8a98040200000000000040000000090818000000000004000000000000600000000000080000028091008000035041200000000a00c402000005500880400000000000000000000000020000000000004000000000000c0000014621008000050509201000008020240200000000084000000000600800000000000002000004081c402000000000000800000000708100000000000030000000004206000000040440000000048090080000008c520000000000000040000054038800000021a03100800005010d201
  | 7, 40 => 0x4204000000a03880400000a809100800000010c1000000000000002000014443480400002886090080000450852010000020880402000000001840000000006088000000000000030000000024200000000a1008040000000010810000000000002000000018a2000000000000008000000460100000000000000100000050824020000012310804000028282100800000000000300000000000020000000018408000018260100000000000000300000000082000000000038400000000000001000000480a201
  | 7, 41 => 0x802000000000000010000000000002000000480a201000004080c402000000630080400000240710000000435042000000000004206000000000001000000000000180000000121000000020988402000000000840c000000407100800000500e201000000001c204000000000000000000000000100000434c1201000000110240200000000000080000228609008000000000003000000a80c4020000000018408000001c031008000000904200000000001c20600000000000000000000070800000045085201
  | 7, 42 => 0x208804000000000410400000021a861008000000000002000000518840200000540088040000024621008000025440201000006aa004020000000000010000000000000000000000000300000000000080000055008804000000000000000000000e1030000000000004000000003840c000021a86100800000000210300000a020a402000000001840000000000308000000008c5201000008a10a40200000000000000000282629008000000000003000000000000400000000000000000000000008000000885201
  | 7, 43 => 0xb212402000000000000800000042010080000048c420000000000000060000012018800000002460900000001040e201000008a88040200000004344000000182601008000035041201000000000000000000000484080000000000010000035406201000006aa004020000000000010000000000001000000000000300000000000040000095100804000000000001800000004110000000000000080000000000000000022a621008000003806200000008a08240200000554008040000000000018000000000000
  | 7, 44 => 0x86a18402000000a310804000000007080000003504120100000000000080000000000000000000007080000004010120100000a0a184020000000000004000000409100800005250c2010000005004402000000000840000001a80110080000000121020000000000000000000000000800000000308000000000021020000000000006000000000000400000000108000000304c0200000000000000400000000000040000000010818000000900201000000018820000000000000080000000000018000051081201
  | 7, 45 => 0x208804020000000000000000000020080000000000210000000002182000000000410400000000009081000004500e2010000000202200000010c0188040000000030818000000000002000002080c40200000d540080400000000000200000001051000000000000008000000000000c0000000000010000000012102000000000c20400000000000080000218031008000000000004000000000c20400000000000080000000000018000000006100000000000000000001443048040000028031008000045041200
  | 7, 46 => 0x1c200000000004840c00000000308000000000121020000000208200000000e10080400002128010080000000061030000001200402000000e018804000002407100800000000210000000000000040000000310400000000003081000000000000200000011924020000000000008000000060080000000090520100000000000040000000000000000002407100000000500e201000000b082402000000000000c0000000000010000000000003000000000000800000000000080000024071008000003806201
  | 7, 47 => 0xc204000000000840000000240710080000000000000000020880402000000000000c000008220100800000000000000000000000060000014048804000018a621008000041504201000002a01c4000000115300800000012a6210080000000000030000000208200000000000000c00000000000180000000000010000000000004000001501880400000000000000000000c01000000000024206000000000000c0000000800800000000000000000006200c400000000000000400000248090080000454c0201
  | 7, 48 => 0x18a200000000000000c0000000000018000000000002000000000000600000000484080000028031008000035500201000000501c40200000000184000000024649008000000104100000000101c40200000000084000000000000018000003806201000000900c40000000540488040000000620800000035085201000008a10a40200000120188040000000030818000000012100000000901c40000000d410480400000000708100000000c4100000000020020000000000000100000000000010000000000003
  | 7, 49 => 0x101c402000000000001000000006208000000415042010000000000006000000000001000000040710080000000c1100000000521840200000000184000000000000010000000002103000008a004402000000001840800001aa011008000000002102000000000c20400000000084080000080031008000000000004000004aa084020000041100800000000000001000000480e200000006098040000000004104000000024031008000000000001000000000000600000000084080000200809000000020504201
  | 7, 50 => 0x900c4000000002410804000001c0310080000048c12010000000024206000004103880400000240310080000450c1201000008a082402000001210480400000000308000000314c420100000a221a4020000095100804000001482100800000280e201000008a18240000000000000100000000000018000000002102000006a004402000009510080400000a80710080000254402010000000000006000000003840c000028084900800000000000000000052024020000015018804000002401100800000290c201
  | 7, 51 => 0x40000002414804000012a20100800000488520100000000000040000085038804000000009080000000000000300000208044020000041430804000002403100000001040e201000000020820000000161008040000000000000000000100100000000901c40200000c13008000000000030810000000000002000006a88040200000022048040000182601008000002806201000000100c4020000002434804000021a809008000000040100000000000000400001143048040000000000010000000000002
  | 7, 52 => 0x4a8824020000014038804000002407100800000090c200000000002420600000000000040000014031008000000006103000000101c4000000041100804000020a8210080000048062010000000000000000000a00880400001aa03100800000480220100000000242000000012008804000000062080000000000000400000a6a0240200001142148040000000090810000000806201000000000420400000000384000000000090818000000002100000000001c200000000201880400000000000180000038c9201
  | 7, 53 => 0x200000020188040000000000000000000000000000002a8044020000081038804000002460900800004548120100000000000060000000310400000000000000000004500e2010000000004206000000000840000000000000100000028c12010000009014402000000000000800000000000180000000000030000000000000000000a1048040000024051008000000000003000000000000600000000000080000000000010000003901201000000000000600000c10388040000000070818000000000002
  | 7, 54 => 0xa2000000012018800000022a601008000000806200000000000000000001153248040000024051008000035041200000000000000600000d40488000000004629008000000000004000004a9884000000000000000000021a821008000000006100000008a1824000000041100804000019203100800002040e20100000002002000000109048804000012a011008000021406201000000501c40200000000000000000128209008000000002103000002080c40200000000000080000000000000000000012103
  | 7, 55 => 0x609804020000000430400000000060880000000000610300000000242060000000018400000000000000000000010010000000000042040000000000008000000000001800000280e2010000000000008000000003840c0000024011000000000101100000008a082402000011500880400002020310080000104c1201000000900c402000000000001000000140310080000000121030000005004402000010541080400000000000100000504c4201000000000820000001141048040000000090800000002802201
  | 7, 56 => 0x101c402000010d048804000000000002000000080e20100000a4a1840200000810188040000000820800000042500201000002a804402000000003840000001a8429008000000000004000000001c206000000000000c000022842900800000010c1000000082a08400000000000000c000001460900800000000000300000090824020000000000008000001c03100800000000e100000004080c4020000144424804000028880900000000000000100000a020a402000000004840000000a80710080000018c0201
  | 7, 57 => 0x40000000018400000001403100800000000e103000000700c40200000004044000000000030818000035041201000006a80c402000000000840c00000048010000000000061030000020902402000001642480400000000908000000000021000000000000008000014532480400000240710080000000000030000000000008000000003840000000048690080000350062010000001212402000000041040000001aa0110080000038062000000000000004000000000840c0000000000010000025406201
  | 7, 58 => 0x18820000000000000000000024071008000000104100000008a18240200000c13008040000004829000000000000000000004a80c40200000003144000000228429008000003904201000008a18240200001404348040000000000000000010402200000000101c40200000000084080000000800800000000002100000000001c206000000000000c000022860900800000280e201000000101c4020000000000010000021a4090080000000000020000000004204000000000000c0000004821008000035085201
  | 7, 59 => 0x600000954108040000288869008000000000003000000000000000000d41048000000212091008000004806201000000000000800000000184000000000868800000004881201000000018a2000000012300804000001486900800000000e100000006a0044000000000104400000000000000000000480e201000000100c402000000041440000000040310080000000c410000000001882000000000038408000002c4090080000310062010000001180402000000a10480400001a8091008000000000002
  | 7, 60 => 0x400000000000100000000000010000000000002000000500c402000000201880400000046290080000415042010000000004204000000000000c000021a8610080000000061030000082a0840200000001004000000000010800000000000003000000000000000001402148040000000000018000000000002000008a980402000000e0188000000000000018000000000003000000b10240200001414308040000000090800000000012100000008a18240200000000000080000000000000000035085201
  | 7, 61 => 0xa0a084020000100404804000000020080000000480620100000a0a1840200000001004000000000000010000010440201000000001c20400000000000000000014071008000000905201000006a00c40200000000000100000000090800000004806201000000018220000000004344000000082809008000000000003000000000c2000000012038800000012a2010080000204c0201000000000000200000064108040000000000018000025440201000000100c402000000001840c000021a849008000045406200
  | 7, 62 => 0xa0992402000000000000c00001aa80100800000000000400000000000040000000000000000000000002000001044020000000000000060000016414804000021a0310080000000061000000000004206000001501880400000000908000000028c020100000000000000000145204804000021a8610080000000000020000082a08402000001501880000001a8209000000041504200000000000000600000000184000000082011008000035041201000000000000600000000000100000182601008000000002100
  | 7, 63 => 0x420000000410088040000000070800000000000000000008a01c402000000000000c00001aa011008000000000000000000500c4020000000000008000012a201008000000100100000000000000400000120088040000182071008000021481201000008a80440200000000000100000000000010000000000004000000000000200000023108040000000200800000045085201000002090240200000d5008800000000007080000000010c100000000000420400001153008040000228209008000000000003
  | 7, 64 => 0x8a082400000000000000c000000020880000000480e201000000318040200000000000080000000010810000000000003000006a10a4020000000008400000000000001000000000000100000000042060000000000008000000020880000000080e201000006a02440200000000000100000000000010000040101201000000101c402000004131480400000000000200000000c4100000000908240200000000184080000004201008000000000004000000101c402000011410480400000a8091008000000901200
  | 7, 65 => 0x6221a400000000000840c000000086880000000000610000000000000040000041100804000028a409008000000000004000000000000600000c1018804000000009081800004350c200000000b1924020000000000008000002a0310080000048c42000000000000004000000000000c00001a8011008000004802201000000000000000000004104000000000000008000000012100000000000c20000001413248040000000000010000025500201000000020020600001143048040000000090818000000840200
  | 7, 66 => 0x8a8804020000000300400000029260900800000480e2010000062988400000000a430804000000080880000000000e1030000020824402000000000840000000142090080000058c1201000000900c40200000000000100000000070800000000040100000000000000600000d410480000000046210080000008062010000000000004000009501880400001aa80100000002544020100000a2182402000000a4308040000004031008000000000003000006a08240200001151048040000000030800000003806200
  | 7, 67 => 0x188200000000001840000000000708000000304c02010000000000006000000000000800000a80910080000154c0201000000101c400000000003840c000000000001800001500e20000000000242000000000400400000001407100800000000000400000000000060000000000010000000062080000000080e2000000009080402000000003840800000240310080000314c420100000000000040000000000008000028a809008000025041201000000000000000000020388040000000820800000000000002
  | 7, 68 => 0x500c4020000140214804000002403100800000000e1020000020a004020000000000000000000462100800000010010000000a090a402000000000001000000240710080000000000020000000000004000000000000400000000000100000350412000000000080200000000000000c000000003080000000380620100000001882000000095100804000000082880000001500220100000000000060000000434400000012a0110080000000000020000000000008000000e4048040000000070800000000000003
  | 7, 69 => 0x629884020000095104804000000062880000004350c2010000060980400000014420480400000008288000000254c4200000006098040200001151008040000000090800000000000000000008a804402000011430480000000000108000000454c020100000000000060000000410400000000000001800004500e201000000100c402000000a0388040000218031008000045041201000000000000600001494048040000000000010000003806201000000000c206000000000000c0000024051008000004802201
  | 7, 70 => 0x80000000000008000029a809008000000000001000006081c40200000000000080000000090818000035500201000004081c402000000000000800001aa801008000040406201000008a10a40200000000000100000000000000000000006100000000000c206000000003840800000240110080000028402010000001188400000000201880000000000000200000008c1200000000000000400000120088040000000000008000002806201000004a80c40200000120288040000004031000000000000000
  | 7, 71 => 0x60000012104804000001c0310080000028062010000000000002000000000000000000002008000000058c52010000000000008000000000000000000000000180000009042000000082a08400000000010040000000140710080000000000040000000000006000010d43080400001aa0110080000000000000000000000006000000000000c0000000000010000000000004000000000000400000c53108000000000820800000000000002000008a80c4020000016314804000000000002000000480a201
  | 7, 72 => 0x188200000000a008804000012820900800000080e201000000018820000000000000080000000868800000000000002000002a804400000000000000c00000000000200000000000020000000000004000000000000800000246490080000000121020000000000004000000000840800000000000000000000000030000000000006000009500880400000000000180000048852010000000000006000000000000800001a8209008000035500201000000001c20400000000000000000228609008000003806201
  | 7, 73 => 0x9202402000000000000c00001a80310000000009012010000000000008000000000000c0000004861008000035504201000002a01c402000000000000800000000000100000415042010000001218402000000000000c000000000001800000000e103000000000c20000000000144000000000070800000000000002000004a804402000000000000c0000182031008000025500201000004080c40200000951008040000000000018000004802200000000101c4000000000300400000001401100800004240e201
  | 7, 74 => 0x188200000005404880000000006208080000450c12000000009102402000000000000000001a8429008000005006201000006a902402000000001840800000000000080000028412010000086a1840000001143048040000000000020000000002100000000001c20000000000000080000004821008000000104100000000000000000000000000040000000000018000000000001000000700c402000000000840c000012a6210000000350412010000009102402000004141480400000006088000000048c0201
  | 7, 75 => 0x6000000004840c0000004649008000035500201000000000000000000000000080000000000010000045085201000000100c4000000000018408000018a62100800004240620100000000000040000115104804000020007100800000480e200000000000000400000140488040000212071008000000806201000000000420000000020388000000000000010000010440201000006480c40200000000000080000000000018000000000004000004a9884000000000000008000000000001800000080e201
  | 7, 76 => 0x40000012018804000000000001800000390120100000a2a0240200000c5038800000020a8210080000000000010000000000004000000003840000000280710080000000000010000000000002000000a40480400000008208000000000000030000000000006000000000000c00000000000100000000000040000009014402000004103880400000008008180000104062010000000000004000000004840c0000000030800000005840201000008681c400000000004840c0000000000018000000000003
  | 7, 77 => 0x900c400000005500880400002282090080000424062010000000000002000000201880000002282090080000000c0100000000118240200000120088040000000000000000000002103000000100c402000004100880400000240110080000000000020000000000008000000000000c00000246210080000254c42000000000000000000000000000c00000000108180000314c42010000000000004000000031040400000000308000000450c120100000000000060000145434804000020a8210000000028c0201
  | 7, 78 => 0x2a00440200000003144000000000010818000003904200000000900c402000000040040c000000082080000003540620100000a0192402000000040040c000021a031000000000006102000004aa084020000000000010000000000001800000000000000000001822000000002038804000028a86900800004504120000000000000040000000000000000000062080000000000000200000000242000000144324804000022a011008000000006100000002088040200000000000000000200031008000010406201
  | 7, 79 => 0x100c402000000000001000000000308100000000000000000000000004000000001840c000000003081800000480a201000004a880402000000004840c000012a801008000040406201000000000000400000c501880000000240510080000048022010000000000008000010541080400000000908180000000c4100000000000000200000000000100000000000018000000000001000004081c40200000d4104804000008220100800000000e103000006210240200000411008040000000070818000000885201
  | 7, 80 => 0xd410480400000000000100000000000040000001182402000011410480400000a80710080000000121020000003180400000011410480400000000308180000000021020000005004402000000004840000001826010080000001051000000000000008000000a00880400000280910080000028c4201000008a98040200000c50388040000004071008000000002103000000b1824020000055008804000000002080000002140e201000000500c40200000d42148040000188869008000000000002
  | 7, 81 => 0x6a80c400000000a00880400002888690000000450c12010000000000000000008520480400000000000180000000061030000086a184000000100404804000001c03100800002544020100000000000040000000104400000001403100800002040620100000000000060000000000008000018a621000000000000002000000121240200000000000100000000000018000004806200000004a082402000000641080000000000308180000000061020000000080200000000a0488040000000000018000000002103
  | 7, 82 => 0x4206000000a038804000000007080000000004010000000a4a02402000000000000c000000000002000000080e200000006280c402000000000000800000140910080000000121020000000000000000014021480400000040310080000355002000000000004206000000001840000002000710080000510c92010000000000006000000a410804000000000001000002140620100000090144020000000000010000000082080000000000e103000000018820000000000000000000004031000000003840201
  | 7, 83 => 0x40000000000000000000000001000000001210000000000000040000115300800000000000000800000090d2010000000000006000001404880400000000000200000000000020000000000004000010541080400000824290080000000000040000000004204000004110080400000006008000000150022010000020804402000000000000800001aa2090080000314c4201000000000000400000c401880400000000000180000000021000000000000004000000a048804000028264900800000480e201
  | 7, 84 => 0x600001000388040000000070800000000000000000000900440200000120188040000000208800000002806201000000000c20000000000000080000000000010000004802201000000719240200000000484000000024071000000000806200000004a80c4020000000400400000000000001800004140e201000000000c2060000115204804000000000002000004000620100000091824020000040018804000000001080000000010110000000a2a18402000000000000c0000000000018000000000003
  | 7, 85 => 0x800000a8091008000040101200
  | 8, 0 => 0x19220200000000184000000000030808000000000000000000001c20000000000384040000000000018000000000002000000018020000000000000100000000820808000000000000000000020a200000000000000c00000008488080000001011010000000218202000000043040400000008088080000000c4101000000002420000000000384000000000070808000000000002000000000000000000004344000000000000000000000041100000000000000000000000000080000000648808000000000003
  | 8, 1 => 0x102202000000000000c00000000708080000000000030000000000006000000021440400000000308000000000c11010000000024202000000000000c00000000308080000000411010000000024202000000043440000000000000180000000061010000000000004000000031040000000008688080000000c5101000000000420200000004104040000000000000000000041100000000010a20200000004244040000000808808000000041101000000000c20000000002144040000000000010000000081101
  | 8, 2 => 0x1882020000000424404000000000001800000010410100000001822020000000000008000000000002000000000a10100000000142020000000300400000000000001800000000e1010000000180202000000000000c0000000628808000000012101000000000c20000000000000080000000000008000000002101000000021a2000000000008404000000000001000000010d1010000000024202000000000000c0000000868808000000040101000000000000200000001044000000000000020000000041101
  | 8, 3 => 0x40000000048400000000001080800000010d10100000000042020000000214404000000080080800000000000400000000042020000000430404000000086880800000000000200000000000040000000000000000000020880800000000e1010000000000000000000031040400000000000180000000401010000000024202000000001840400000000000180000000c010000000002002020000000300404000000000000000000000a1010000000192202000000000000000000002008080000000c4101
  | 8, 4 => 0x192202000000043440400000008288080000000c01010000000000006000000010440400000000308080000001041010000000024200000000000000000000000000180000000c9101000000000c202000000000000800000006088080000000000000000000004200000000043040000000000000000000000c11010000000000000000000000000000000008208080000001051010000000212202000000003840000000004088080000000c0101000000010220200000000000080000000070808000000041100
  | 8, 5 => 0x6000000040440400000008488080000000121010000000000006000000000000000000000000100000000851010000000188200000000003840400000006208000000000c01010000000000000000000000000c0000000070808000000002101000000021820200000000084040000000860808000000000002000000000c2020000000018404000000060880000000010c101000000001c202000000000000c000000020880800000000e101000000000000400000000000040000000820800000000000002
  | 8, 6 => 0x18a20200000000000080000000050808000000002101000000000c202000000000000c0000000868808000000012100000000001c202000000004840400000006088080000000c1101000000008220200000002044040000000090808000000109101000000000000000000000000000000000428808000000000002000000008020200000000184040000000090808000000000003000000000000600000000384040000000090800000000012101000000000c2020000000000008000000001080800000010c101
  | 8, 7 => 0x4000000000001000000008510100000000000000000000048404000000000000800000000000300000000000060000000000008000000060080800000000e1010000000202202000000010040400000000000100000000000000000000014202000000043440400000000000180000000000030000000000004000000031040000000000000180000000c4101000000000420200000001044040000000010808000000101100000000020820000000003044040000000000000000000000003
  | 8, 8 => 0x1022020000000204404000000001080000000010c1000000000014202000000000840000000000908000000000000030000000202202000000000000c0000000070800000000000003000000001c200000000010040000000000000080000001001010000000202202000000000000800000008088080000000811010000000000002000000000001000000000000180000000000020000000180202000000040440400000000908080000000c51000000000004200000000031040000000000000100000000c4101
  | 8, 9 => 0x1822000000000048404000000000001800000010510100000000802020000000100404000000009080800000010d1000000000208202000000031440400000000000080000000000030000000000006000000002840400000000108080000000411000000000200200000000001840400000004288080000000811010000000000002000000000000000000000308000000000c5101000000018a20200000001044040000000010808000000002101000000018820200000000000080000000030808000000000000
  | 8, 10 => 0x4202000000043040400000000000000000000c4101000000018a200000000040040400000008208080000001001010000000000008000000000000c000000007080000000000e101000000001420200000003004000000000090808000000000003000000000c20200000000084000000000860800000000000003000000000000600000000084040000000860808000000040101000000000000400000000184000000000070800000000012101000000001c20200000000000080000000090808000000000000
  | 8, 11 => 0x20a202000000000000c0000000608800000000000002000000000000400000000384040000000608808000000100101000000010a20200000003244040000000000018000000000002000000002420200000004044000000000820808000000006100000000018220000000000084040000000608808000000000003000000021820000000000000040000000428808000000000000000000001c200000000040040400000000000080000000c9101000000000000000000000084000000000860800000000105100
  | 8, 12 => 0xc20200000004044000000000200800000000101101000000001c20200000003104040000000050808000000006101000000000c202000000031040400000000308080000001051010000000212202000000000000400000006288000000000000000000000000004000000000000000000000108000000000000030000000014202000000000000c00000000000100000000021000000000004202000000000000c000000086080800000000e101000000018820200000000000000000000828808000000012101
  | 8, 13 => 0x18a2000000000400400000000001080800000010c1010000000082202000000000000c00000006288080000000021000000000212202000000000840400000008008080000000c910100000000000040000000000008000000080880000000000e1010000000000000000000001840400000008088080000000061010000000102202000000003840400000000000100000000c9101000000021a202000000042440400000006208000000000c1101000000002420000000002044040000000620808000000041101
  | 8, 14 => 0x20220200000000000000000000600808000000000004000000008220200000000484000000000000000000000000002000000002420200000000000080000000628800000000100101000000002420000000000000040000000628808000000002100000000008020000000000084040000000200808000000000000000000000000600000000000080000000000000000000085101000000000000000000000000080000000408808000000081101000000018020200000004344040000000000000000000000000
  | 8, 15 => 0x420200000000084040000000860808000000000004000000010a202000000031040000000000000180000000000010000000102202000000000000c000000000001800000000e1010000000000004000000041040000000002088080000000c5101000000020020000000000000080000000000010000000105100000000020020200000000484000000000000000000000012101000000000000600000001004000000000200808000000104101000000000000400000003044040000000000018000000000002
  | 8, 16 => 0x20a202000000031440400000000000100000000c01010000000000006000000000001000000008288000000000000030000000182202000000041440400000006488080000001011010000000000006000000004840400000000508080000000000000000000000000000000000000c000000000000800000000000300000000802020000000410404000000001080800000010c101000000000000400000004004000000000070808000000100101000000020a20200000000184000000000628808000000000003
  | 8, 17 => 0x2122020000000048404000000020080800000000000300000000000060000000000008000000003080000000000000200000000000040000000018404000000000000000000000e101000000010a202000000040040000000000000000000000000000000000000006000000031440400000000108080000001051000000000208200000000041440400000000308000000000c1100000000000c202000000030440400000008608080000001001010000000000000000000020440400000008088000000000c9101
  | 8, 18 => 0x60000000204404000000020080000000010110100000000000000000000400404000000064880800000010d1010000000192202000000003840000000000508080000000121010000000082202000000000000800000000000000000001051010000000004200000000043040000000002008080000001041010000000208202000000000000c0000000428808000000000001000000000c2020000000434404000000080880800000000e1000000000208202000000000000c0000000090808000000000002
  | 8, 19 => 0x1c2020000000048404000000080880800000000e101000000021a200000000031040400000002008080000000c510100000000000060000000104400000000001080800000000000200000001802020000000048400000000060880000000000a101000000000000600000000000080000000030800000000081101000000018a20200000004144000000000648808000000000003000000018a20200000000084040000000000018000000000004000000000000000000000184040000000620808000000104101
  | 8, 20 => 0xc202000000000000400000000000180000000411010000000082202000000003840000000008488080000000061010000000212202000000040040400000000308080000000c0100000000000c2020000000300404000000000000000000001210100000000000000000000000008000000000000000000000e101000000021220200000000000040000000848808000000000003000000008020200000004144040000000000000000000105101000000000000200000003044040000000848808000000000003
  | 8, 21 => 0x2182020000000414404000000001080000000000000100000000000000000000000000000000000000800000000000000000000000060000000430404000000000001000000001210100000000000060000000300404000000060080800000000e10100000000000000000000310404000000000001000000000000200000002082000000000434404000000084880800000000000200000000000000000000104404000000000000800000010110000000000000040000000400404000000086880800000010d101
  | 8, 22 => 0x208200000000000000800000000308080000000c1101000000000000800000004104040000000000010000000000002000000002420000000000084040000000860808000000000000000000000000800000003104040000000000010000000040100000000000000600000003244040000000030808000000105101000000001c20200000004344000000000090808000000000000000000000000400000003004040000000000018000000000000000000000000600000000384040000000628800000000002101
  | 8, 23 => 0x608808000000000000000000000c200000000000000000000000000180000000c01000000000208200000000000001000000000000100000001041010000000000000000000004840400000008008000000000000000000000000002000000000000000000000000180000000c910100000000000040000000214404000000007080800000000e100
  | 9, 0 => 0x8000000000001000000000000200000000000040000000000000000000000001000000000000000000000000040000000000000000000000001000000000000200000000000040000000000000000000000001000000000000200000000000040000000000008000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 59 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 59 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_816 : ∀ i, 816 ≤ i → i < 818 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 816 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 818 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))))))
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
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1615 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1600 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1615 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)))))) (range_split (range_split (range_split (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))))) (range_split (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392)))) (range_split (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split z7_1456 (range_split z7_1472 z7_1488))) (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 429 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 429 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 3, 67)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (22695962397474069479445637154322456415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97216__k12_aux

theorem PEqualNP.Outside.V_meta_97216__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397474069479445637154322456415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397474069479445637154322456415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97216__k12_aux.upper, PEqualNP.Outside.V_meta_97216__k12_aux.lower⟩
